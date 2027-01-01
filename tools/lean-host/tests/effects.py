"""Integration tests for calls and federated documents in a disposable app.

Run python tools/lean-host/tests/effects.py after building readings-census and
the Java host. The package uses only this process's loopback HTTP server.
AREST_TEST_HOST names another host to serve the app with (js, cs, rust, wasm, py
or durable), built as hosts.py says. The app is compiled with the Java host.
"""

import datetime
import json
import mailbox
import os
import random
import shutil
import socket
import sqlite3
import subprocess
import sys
import threading
import time
import unittest
from contextlib import closing
from http.client import HTTPConnection
from email.message import EmailMessage
from http.server import BaseHTTPRequestHandler, HTTPServer
from pathlib import Path
from urllib.parse import parse_qs, quote, urlsplit


ROOT = Path(__file__).resolve().parents[3]
TOOLS = ROOT / "tools"
CENSUS = TOOLS / "lean-host/.lake/build/bin/readings-census"
CLASSPATH = os.pathsep.join(str(TOOLS / p) for p in (
    "java-runner", "lib/sqlite-jdbc.jar", "lib/slf4j-api.jar",
))
JAVA = ["java", "-Xss512m", "-Xmx4g", "-cp", CLASSPATH]
EXE = ".exe" if os.name == "nt" else ""
HOST = os.environ.get("AREST_TEST_HOST", "java")


def program(name):
    """The program itself: one installed as a shim would outlive the shim a test stops."""
    return subprocess.run([name, "-e", "console.log(process.execPath)"], capture_output=True, text=True).stdout.strip()


BUN = program("bun")
HOSTS = {
    "java": [*JAVA, "Host"],
    "js": [BUN, str(TOOLS / "js-runner/host.js")],
    "node": [program("node") if HOST == "node" else "node", "--no-warnings", str(TOOLS / "js-runner/host.js")],
    "cs": ["dotnet", str(TOOLS / "cs-runner/host/bin/host/cs-host.dll")],
    "rust": [str(TOOLS / ("rust-host/target/release/arest-serve" + EXE))],
    "wasm": [BUN, str(TOOLS / "rust-host/host.js")],
    "py": [sys.executable, str(TOOLS / "py-runner/host.py")],
    # over a database that answers, and refuses, as a Durable Object's does (js-runner/durable-emulator.js)
    "durable": [BUN, str(TOOLS / "js-runner/host.js")],
}
# how many times the Java host's time limits a case has on another
PATIENCE = {"java": 1, "wasm": 15}.get(HOST, 12)


def durable(name, store):
    """What the environment of a host over a Durable Object's database names it by."""
    return {"AREST_DURABLE_DB": str(Path(store) / "store.db")} if name == "durable" else {}


PAGE = """# NAME
**Last Updated:** May 1, 2026
**Not** a field
**Star:** a * b
**Empty:**

- [One](https://example.com/one): the "first", at C:\\new
- [Two](https://example.com/two)
- three
"""
READINGS = r"""
Domain 'trial' has Description 'A parcel dispatched to a local depot.'.

App is an entity type.
Form Factor is a value type.
App has Form Factor.
  Each App has at most one Form Factor.
App 'reader' has Form Factor 'split-view'.
App answers authorization with Fact Type.
  Each App answers authorization with at most one Fact Type.

Dispatch is an entity type.
Parcel is an entity type.
Parcel Code is a value type.
Parcel Note is a value type.
Receipt Code is a value type.
Extra Code is a value type.

Dispatch is released.
Dispatch is archived.
Clerk Code is a value type.
User Guide is a value type.
Clerk Code identifies Dispatch.
  Each Clerk Code identifies at most one Dispatch.
  For each Dispatch, at most one Clerk Code identifies that Dispatch.
Dispatch concerns Parcel / Parcel receives Dispatch.
  For each Dispatch, at most one Parcel receives that Dispatch.
Parcel has Parcel Code.
  Each Parcel has at most one Parcel Code.
Parcel has Parcel Note.
  Each Parcel has at most one Parcel Note.
Parcel has Receipt Code.
  Each Parcel has at most one Receipt Code.
Parcel is accepted.
Parcel is delivered by Federation.
Parcel is exempt.
Parcel has Extra Code.

<!-- The same uniqueness is stated twice. Its span is shared, while
     a refusal retains both occurrences in declaration order. -->
Each Parcel has at most one Parcel Note.

Parcel is sorted.
Parcel is labelled. **
** Parcel is labelled if that Parcel is sorted.
Parcel is scanned.
Parcel is sealed.
Parcel is sealed if that Parcel is scanned.
Parcel is weighed. +
Parcel is inspected. ++
Parcel is routed. *
* Parcel is routed if that Parcel is sorted and it is not true that that Parcel is exempt.

State Machine Definition 'dispatch work' is for Object Type 'Dispatch'.
Status 'packed' is initial in State Machine Definition 'dispatch work'.
Transition 'release parcel' is defined in State Machine Definition 'dispatch work'.
Transition 'release parcel' is from Status 'packed'.
Transition 'release parcel' is to Status 'released'.
Transition 'release parcel' is triggered by Event Type 'Dispatch is released'.
Predicate 'tell depot' is performed during Transition 'release parcel'.

Transition 'archive parcel' is defined in State Machine Definition 'dispatch work'.
Transition 'archive parcel' is from Status 'packed'.
Transition 'archive parcel' is to Status 'archived'.
Transition 'archive parcel' is triggered by Event Type 'Dispatch is archived'.
Predicate 'file parcel' is performed during Transition 'archive parcel'.
Transition 'check parcel' is defined in State Machine Definition 'dispatch work'.
Transition 'check parcel' is from Status 'packed'.
Transition 'check parcel' is to Status 'checked'.
Transition 'check parcel' is triggered by Event Type 'Clerk Code identifies Dispatch'.
Domain 'trial' connects to Federation 'vault'.
Federation 'vault' has URL 'SERVER'.
Federation 'vault' authenticates with Header 'Authorization'.
Function 'file parcel' is backed by Federation 'vault'.
Function 'file parcel' has callback URI '/archive'.
Function 'file parcel' is called with HTTP Method 'POST'.

Domain 'trial' connects to Federation 'depot'.
Federation 'depot' has URL 'SERVER'.
Federation 'depot' has Header 'Content-Type' with Header Value 'application/json'.
Function 'tell depot' is backed by Federation 'depot'.
Function 'tell depot' has callback URI '/receive'.
Function 'tell depot' is called with HTTP Method 'POST'.
Function 'tell depot' reaches its subject through Fact Type 'Parcel receives Dispatch'.
Function 'tell depot' sends Role 'ParcelHasParcelCode.2' to JSON Path 'code'.
Function 'tell depot' sends Role 'ParcelHasParcelNote.2' to JSON Path 'note'.
Function 'tell depot' fills JSON Path 'label' with Body Template 'Parcel {code}{?note}\n\{x\} {note|quoted}{/note}'.
Function 'tell depot' yields Role 'ParcelHasReceiptCode.2' from JSON Path 'id'.
Function 'tell depot' yields Role 'ParcelHasExtraCode.2' from JSON Path 'extra'.
Function 'tell depot' asserts Fact Type 'Parcel is accepted' on success.
Function 'tell depot' asserts Fact Type 'Parcel is delivered by Federation' on success.
Function 'tell depot' asserts Fact Type 'Parcel is exempt' on success.
Event Type 'Parcel has Receipt Code' can be created by Predicate 'tell depot'.
Event Type 'Parcel is accepted' can be created by Predicate 'tell depot'.
Event Type 'Parcel is delivered by Federation' can be created by Predicate 'tell depot'.

Domain 'standby' connects to Federation 'inbox'.
Domain 'trial' connects to Federation 'inbox'.
Federation 'inbox' has URL 'SERVER'.
Source 'releases' has URL 'SERVER/releases'.
Source 'releases' uses Connector 'read releases'.
Connector 'read releases' translates with Translator 'json'.
Function 'read releases' belongs to Domain 'trial'.
Function 'read releases' is backed by Federation 'inbox'.
Function 'read releases' has callback URI '/releases'.
Function 'read releases' is called with HTTP Method 'GET'.
Function 'read releases' yields Role 'DispatchIsReleased.1' from JSON Path 'id'.

Letter is an entity type.
Letter Text is a value type.
Letter Mark is a value type.
Letter says Letter Text.
  Each Letter says at most one Letter Text.
Letter answers Letter Mark.
Letter was sent at Timestamp.
  Each Letter was sent at at most one Timestamp.
Domain 'trial' connects to Federation 'post'.
Federation 'post' has URL 'https://post.example'.
Source 'letters' has URL 'https://post.example'.
Source 'letters' uses Connector 'read letters'.
Connector 'read letters' fetches with Fetcher 'mbox'.
Connector 'read letters' translates with Translator 'json'.
Function 'read letters' is backed by Federation 'post'.
Function 'read letters' has callback URI '/{folder}'.
Function 'read letters' is called with HTTP Method 'GET'.
Function 'read letters' has Query Parameter 'from' with Parameter Value '{sender}'.
Function 'read letters' reads rows at JSON Path '$.messages'.
Function 'read letters' yields Role 'LetterSaysLetterText.1' from JSON Path 'message_id'.
Function 'read letters' yields Role 'LetterSaysLetterText.2' from JSON Path 'own_text'.
Function 'read letters' yields Role 'LetterAnswersLetterMark.1' from JSON Path 'message_id'.
Function 'read letters' yields Role 'LetterAnswersLetterMark.2' from JSON Path 'in_reply_to'.
Function 'read letters' yields Role 'LetterWasSentAtTimestamp.1' from JSON Path 'message_id'.
Function 'read letters' yields Role 'LetterWasSentAtTimestamp.2' from JSON Path 'date|iso'.
Tray is an entity type.
Shelf Mark is a value type.
Keeper Name is a value type.
Tray stands at Shelf Mark. **
  Each Tray stands at at most one Shelf Mark.
Tray was seen by Source. **
  Each Tray, Source combination occurs at most once in the population of Tray was seen by Source.
Tray has Keeper Name. ++
  Each Tray has at most one Keeper Name.
Tray is astray. *
* Tray is astray if that Tray stands at Shelf Mark 'floor' and that Tray was seen by Source 'shelf list'.
Source 'shelf list' has URL 'SERVER/trays'.
Source 'shelf list' uses Connector 'read trays'.
Connector 'read trays' translates with Translator 'json'.
Function 'read trays' belongs to Domain 'trial'.
Function 'read trays' is backed by Federation 'inbox'.
Function 'read trays' has callback URI '/trays'.
Function 'read trays' is called with HTTP Method 'GET'.
Function 'read trays' yields Role 'TrayStandsAtShelfMark.1' from JSON Path 'id'.
Function 'read trays' yields Role 'TrayStandsAtShelfMark.2' from JSON Path 'at'.
Function 'read trays' yields Role 'TrayWasSeenBySource.1' from JSON Path 'id'.
Function 'read trays' yields Role 'TrayWasSeenBySource.2' from JSON Path '{@source}'.
Function 'read trays' yields Role 'TrayHasKeeperName.1' from JSON Path 'id'.
Function 'read trays' yields Role 'TrayHasKeeperName.2' from JSON Path 'keeper'.
Source 'tray question' has URL 'SERVER/pallets'.
Source 'tray question' uses Connector 'ask for trays'.
Source 'tray question' is for an answer alone.
Connector 'ask for trays' translates with Translator 'json'.
Function 'ask for trays' belongs to Domain 'trial'.
Function 'ask for trays' is backed by Federation 'inbox'.
Function 'ask for trays' has callback URI '/pallets'.
Function 'ask for trays' is called with HTTP Method 'GET'.
Function 'ask for trays' has Query Parameter 'q' with Parameter Value 'moved>={from} AND moved<{until}'.
Function 'ask for trays' reads rows at JSON Path '$.data'.
Function 'ask for trays' pages while JSON Path '$.has_more'.
Function 'ask for trays' pages by Query Parameter 'after'.
Function 'ask for trays' pages from JSON Path '$.next'.
Function 'ask for trays' yields Role 'TrayStandsAtShelfMark.1' from JSON Path 'id'.
Function 'ask for trays' yields Role 'TrayStandsAtShelfMark.2' from JSON Path 'at'.
Function 'ask for trays' yields Role 'TrayHasKeeperName.1' from JSON Path 'id'.
Function 'ask for trays' yields Role 'TrayHasKeeperName.2' from JSON Path 'keeper'.
Tray is described with Keeper Name. *
* Tray is described with Keeper Name iff that Tray has that Keeper Name.
Fact Type 'Tray is described with Keeper Name' is for a call alone.

Page(.name) is an entity type.
Link(.url) is an entity type.
Page Text is a value type.
Page Field is a value type.
Field Text is a value type.
Link Text is a value type.
Page has Page Text. **
  Each Page has at most one Page Text.
Page Field reads Field Text. **
  Each Page Field reads at most one Field Text.
Page links to Link. **
Link has Link Text. **
  Each Link has at most one Link Text.
Source 'page' has URL 'SERVER/pages'.
Source 'page' uses Connector 'read page'.
Connector 'read page' translates with Translator 'json'.
Function 'read page' belongs to Domain 'trial'.
Function 'read page' is backed by Federation 'inbox'.
Function 'read page' has callback URI '/pages/{name}'.
Function 'read page' is called with HTTP Method 'GET'.
Function 'read page' yields Role 'PageHasPageText.1' from JSON Path '{@name}'.
Function 'read page' yields Role 'PageHasPageText.2' from JSON Path '$.text'.
Function 'read page' yields Role 'PageFieldReadsFieldText.1' from JSON Path '$.key'.
Function 'read page' yields Role 'PageFieldReadsFieldText.2' from JSON Path '$.value'.
Function 'read page' yields Role 'PageLinksToLink.1' from JSON Path '{@name}'.
Function 'read page' yields Role 'PageLinksToLink.2' from JSON Path '$.url'.
Function 'read page' yields Role 'LinkHasLinkText.1' from JSON Path '$.url'.
Function 'read page' yields Role 'LinkHasLinkText.2' from JSON Path '$.description'.

Piece is an entity type.
Piece Rank is a value type.
Piece Text is a value type.
Parcel is packed.
Parcel contains Piece.
Piece has Piece Rank.
  Each Piece has at most one Piece Rank.
Piece has Piece Text.
  Each Piece has at most one Piece Text.
Parcel contains fragile Piece. *
* Parcel contains fragile Piece iff that Parcel contains that Piece and that Piece has Piece Text 'fragile'.
State Machine Definition 'packing' is for Object Type 'Parcel'.
Status 'loose' is initial in State Machine Definition 'packing'.
Transition 'pack parcel' is defined in State Machine Definition 'packing'.
Transition 'pack parcel' is from Status 'loose'.
Transition 'pack parcel' is to Status 'boxed'.
Transition 'pack parcel' is triggered by Event Type 'Parcel is packed'.
Predicate 'list pieces' is performed during Transition 'pack parcel'.
Function 'list pieces' is backed by Federation 'depot'.
Function 'list pieces' has callback URI '/manifest'.
Function 'list pieces' is called with HTTP Method 'POST'.
Function 'list pieces' lists Fact Type 'Parcel contains Piece' at JSON Path 'lines'.
Function 'list pieces' orders JSON Path 'lines' by Fact Type 'Piece has Piece Rank'.
Function 'list pieces' sends Role 'PieceHasPieceText.2' to JSON Path 'lines.*.text'.
Slip is an entity type.
Slip Number is a value type.
  The data type of Slip Number is integer.
Parcel carries Slip.
Slip has Slip Number.
  Each Slip has at most one Slip Number.
Function 'list pieces' lists Fact Type 'Parcel carries Slip' at JSON Path 'slips'.
Function 'list pieces' orders JSON Path 'slips' by Fact Type 'Slip has Slip Number'.
Function 'list pieces' sends Role 'SlipHasSlipNumber.2' to JSON Path 'slips.*.number'.
Function 'list pieces' lists Fact Type 'Parcel contains fragile Piece' at JSON Path 'care'.
Function 'list pieces' fills JSON Path 'facts' with Body Template '{#Parcel contains Piece}'.
Function 'list pieces' fills JSON Path 'summary' with Body Template 'Parts\n{#ParcelContainsPiece}'.

Locker is an entity type.
Locker Tier is a value type.
Locker Label is a value type.
Locker has Locker Tier.
  Each Locker has at most one Locker Tier.
Locker has Locker Label.
  Each Locker has at most one Locker Label.
Locker Serial is a value type.
Locker has Locker Serial.
  Each Locker has exactly one Locker Serial.
Locker is active.
Locker opened at Timestamp.
  Each Locker opened at at most one Timestamp.
Federation 'depot' speaks REST Dialect 'payload'.
Object Type 'Locker' is backed by Federation 'depot'.
Object Type 'Locker' has URI '/lockers'.
Object Type 'Locker' is identified at JSON Path 'id'.
Fact Type 'Locker has Locker Tier' is federated at JSON Path 'tier|lower'.
Fact Type 'Locker has Locker Tier' is written through Filter 'upper'.
Fact Type 'Locker has Locker Label' is federated at JSON Path 'label|lower'.
Fact Type 'Locker is active' is federated at JSON Path 'active'.
Fact Type 'Locker opened at Timestamp' is federated at JSON Path 'opened|iso'.

Bay is an entity type.
Bay is available.
Domain 'trial' connects to Federation 'annex'.
Federation 'annex' has URL 'SERVER'.
Federation 'annex' speaks REST Dialect 'path'.
Object Type 'Bay' is backed by Federation 'annex'.
Object Type 'Bay' has URI '/bays'.
Object Type 'Bay' is identified at JSON Path 'id'.
Fact Type 'Bay is available' is federated at JSON Path 'available'.
Harbor Gate(.Code) is an entity type.
Gate Keeper is a value type.
Gate Note is a value type.
Gate Width is a value type.
Harbor Gate has Gate Keeper. *
  Each Harbor Gate has at most one Gate Keeper.
Harbor Gate has Gate Note. +
  Each Harbor Gate has at most one Gate Note.
Harbor Gate is open. *
Harbor Gate is quiet. *
* Harbor Gate is quiet iff Harbor Gate has Gate Keeper and Harbor Gate has no Gate Note.
Harbor Gate has Gate Width.
  Each Harbor Gate has at most one Gate Width.
Domain 'trial' connects to Federation 'harbor'.
Federation 'harbor' has URL 'SERVER/harbor'.
Federation 'harbor' speaks REST Dialect 'arest'.
Object Type 'Harbor Gate' is backed by Federation 'harbor'.

Campus(.id) is an entity type.
Campus is independent.
Parcel visits Campus.
Satellite Campus is an entity type.
Satellite Campus is a subtype of Campus.
Depot supplies Satellite Campus.

Depot(.id) is an entity type.
Depot is independent.
Depot serves Campus.
Depot pairs with Campus.
  Each Depot pairs with at most one Campus.
  For each Campus, at most one Depot pairs with that Campus.
Shelf Code is a value type.
Depot stores Extra Code on Shelf Code.
Depot was inspected at Timestamp.

Visitor(.id) is an entity type.
Visitor is invited.
Parcel awaits Visitor.

Manifest is an entity type.
Manifest has Parcel Code.
  Each Manifest has exactly one Parcel Code.
  Each Manifest has exactly one Parcel Code.
Air Manifest is an entity type.
Air Manifest is a subtype of Manifest.
Air Manifest is signed.

Student is a value type.
Subject is a value type.
Early Enrollment(.Student, .Subject) is an entity type.
Object Type 'Early Enrollment' is independent.
Early Enrollment has Result.
  Each Early Enrollment has at most one Result.
Final Enrollment(.Student, .Subject) is an entity type.
Final Enrollment has alternate- Subject.
Final Enrollment has Result.
  Each Final Enrollment has at most one Result.

Docket(.id) is an entity type.
Docket is independent.
Desk Code is a value type.
Desk Code opens Docket.
Docket is filed.
Docket is opened. *
* Docket is opened if some Desk Code opens that Docket.
Docket is pending. *
* Docket is pending if that Docket is filed and it is not true that that Docket is opened.
State Machine Definition 'docket work' is for Object Type 'Docket'.
Status 'unopened' is initial in State Machine Definition 'docket work'.
Transition 'file docket' is defined in State Machine Definition 'docket work'.
Transition 'file docket' is from Status 'opened'.
Transition 'file docket' is to Status 'filed'.
Transition 'file docket' is triggered by Event Type 'Docket is filed'.
Predicate 'record filing' is performed during Transition 'file docket'.
Transition 'open docket' is defined in State Machine Definition 'docket work'.
Transition 'open docket' is from Status 'unopened'.
Transition 'open docket' is to Status 'opened'.
Transition 'open docket' is triggered by Event Type 'Desk Code opens Docket'.

Barge(.id) is an entity type.
Barge is independent.
Barge Pilot is a value type.
Barge Pilot moors Barge at Timestamp.
State Machine Definition 'barge work' is for Object Type 'Barge'.
Status 'adrift' is initial in State Machine Definition 'barge work'.
Transition 'moor barge' is defined in State Machine Definition 'barge work'.
Transition 'moor barge' is from Status 'adrift'.
Transition 'moor barge' is to Status 'moored'.
Transition 'moor barge' is triggered by Event Type 'Barge Pilot moors Barge at Timestamp'.

Turnstile(.id) is an entity type.
Turnstile is independent.
Turnstile is powered.
Turnstile is active. *
* Turnstile is active if that Turnstile is powered.
Turnstile is stopped.
Badge is an entity type.
Badge is issued.
Badge is endorsed.
Badge is valid. *
* Badge is valid if that Badge is issued.
Badge opens Turnstile.
State Machine Definition 'entry' is for Object Type 'Turnstile'.
Status 'latched' is initial in State Machine Definition 'entry'.
Transition 'admit badge' is defined in State Machine Definition 'entry'.
Transition 'admit badge' is from Status 'latched'.
Transition 'admit badge' is to Status 'unlatched'.
Transition 'admit badge' is triggered by Event Type 'Badge opens Turnstile'.
Guard 'badge check' guards Transition 'admit badge'.
Guard 'badge check' references Fact Type 'BadgeIsValid'.
Guard 'badge check' references Fact Type 'BadgeIsEndorsed'.
Guard 'power check' guards Transition 'admit badge'.
Guard 'power check' references Fact Type 'TurnstileIsActive'.
Transition 'stop turnstile' is defined in State Machine Definition 'entry'.
Transition 'stop turnstile' is from Status 'latched'.
Transition 'stop turnstile' is to Status 'halted'.
Transition 'stop turnstile' is triggered by Event Type 'Turnstile is stopped'.

Crate(.id) is an entity type.
Crate is independent.
Crate Code is a value type.
Trace Code is a value type.
Crate has Crate Code.
  Each Crate has at most one Crate Code.
Crate has Trace Code.
  Each Crate has at most one Trace Code.
Crate is shipped.
Crate is traced.
Crate is returned.
State Machine Definition 'crate work' is for Object Type 'Crate'.
Status 'stored' is initial in State Machine Definition 'crate work'.
Transition 'ship crate' is defined in State Machine Definition 'crate work'.
Transition 'ship crate' is from Status 'stored'.
Transition 'ship crate' is to Status 'shipped'.
Transition 'ship crate' is triggered by Event Type 'Crate is shipped'.
Predicate 'send crate' is performed during Transition 'ship crate'.
Transition 'trace crate' is defined in State Machine Definition 'crate work'.
Transition 'trace crate' is from Status 'stored'.
Transition 'trace crate' is to Status 'traced'.
Transition 'trace crate' is triggered by Event Type 'Crate is traced'.
Predicate 'read trace' is performed during Transition 'trace crate'.
Transition 'return crate' is defined in State Machine Definition 'crate work'.
Transition 'return crate' is from Status 'stored'.
Transition 'return crate' is to Status 'returned'.
Transition 'return crate' is triggered by Event Type 'Crate is returned'.
Predicate 'take back' is performed during Transition 'return crate'.
Function 'send crate' is backed by Federation 'depot'.
Function 'send crate' has callback URI '/crates'.
Function 'send crate' is called with HTTP Method 'POST'.
Function 'send crate' sends Role 'CrateHasCrateCode.2' to Header 'Idempotency-Key'.
Function 'read trace' is backed by Federation 'depot'.
Function 'read trace' has callback URI '/trace'.
Function 'read trace' is called with HTTP Method 'GET'.
Function 'read trace' yields Role 'CrateHasTraceCode.2' from JSON Path 'trace'.
Function 'read trace' is read again until its answer yields.
Event Type 'Crate has Trace Code' can be created by Predicate 'read trace'.
Domain 'trial' connects to Federation 'yard'.
Federation 'yard' has URL 'YARD'.
Function 'take back' is backed by Federation 'yard'.
Function 'take back' has callback URI '/returns'.
Function 'take back' is called with HTTP Method 'POST'.

Check Code is a value type.
Part Code is a value type.
Crate has Check Code.
Crate has Part Code.
Slot Mark is a value type.
Crate stands in Slot Mark. **
  Each Crate stands in at most one Slot Mark.
Crate is weighed by Name. ++
  Each Crate is weighed by at most one Name.
Flaw is a value type.
Inspector(.Name) is an entity type.
Crate has Flaw.
Inspector finds Flaw.
Crate is checked.
Crate is traceable. *
* Crate is traceable if that Crate has some Trace Code.
Fact Type 'Crate is checked' is activated by Predicate 'check crate'.
Fact Type 'Crate is traceable' is activated by Predicate 'check crate'.
API 'CrateIsChecked.check crate' accepts Object Type 'Crate' as parameter.
API 'CrateIsTraceable.check crate' accepts Object Type 'Crate' as parameter.
Function 'check crate' is backed by Federation 'depot'.
Function 'check crate' has callback URI '/check'.
Function 'check crate' is called with HTTP Method 'POST'.
Function 'check crate' sends Role 'CrateHasTraceCode.2' to JSON Path 'trace'.
Function 'check crate' yields Role 'CrateHasCheckCode.2' from JSON Path 'id'.
Function 'check crate' yields Role 'CrateHasPartCode.2' from JSON Path 'parts'.
Function 'check crate' yields Role 'CrateStandsInSlotMark.2' from JSON Path 'slot'.
Function 'check crate' yields Role 'CrateIsWeighedByName.2' from JSON Path 'weigher'.
Function 'check crate' yields Role 'CrateHasFlaw.2' from JSON Path 'reports.*.flaws.*'.
Function 'check crate' yields Role 'InspectorFindsFlaw.1' from JSON Path 'reports.*.by'.
Function 'check crate' yields Role 'InspectorFindsFlaw.2' from JSON Path 'reports.*.flaws.*'.
Event Type 'Crate has Check Code' can be created by Predicate 'check crate'.
Event Type 'Crate has Part Code' can be created by Predicate 'check crate'.
Event Type 'Crate stands in Slot Mark' can be created by Predicate 'check crate'.
Event Type 'Crate is weighed by Name' can be created by Predicate 'check crate'.
Event Type 'Crate has Flaw' can be created by Predicate 'check crate'.
Event Type 'Inspector finds Flaw' can be created by Predicate 'check crate'.
Crate is fragile.
Crate is rented.
Crate is insured.
Crate is packed.
Crate is handled under Crate Code. *
* Crate is handled under Crate Code iff that Crate has that Crate Code and that Crate is fragile.
Crate goes back under Crate Code. *
* Crate goes back under Crate Code iff that Crate has that Crate Code and that Crate is rented.
Crate is followed under Crate Code. *
* Crate is followed under Crate Code iff that Crate has that Crate Code and that Crate is insured.
Fact Type 'Crate is packed' is activated by Predicate 'pack crate'.
API 'CrateIsPacked.pack crate' accepts Object Type 'Crate' as parameter.
Function 'pack crate' is backed by Federation 'depot'.
Function 'pack crate' has callback URI '/pack'.
Function 'pack crate' is called with HTTP Method 'POST'.
Function 'pack crate' sends Role 'CrateHasCrateCode.1' to Header 'Idempotency-Key'.
Function 'pack crate' sends Role 'CrateHasCrateCode.2' to JSON Path 'code'.
Function 'pack crate' sends Role 'CrateIsHandledUnderCrateCode.2' to JSON Path 'care'.
Function 'pack crate' sends Role 'CrateGoesBackUnderCrateCode.2' to JSON Path 'back'.
Function 'pack crate' sends Role 'CrateIsFollowedUnderCrateCode.2' to JSON Path 'trail.last'.
Function 'pack crate' fills JSON Path 'marks.Hold-On' with Body Template '<{care}>'.
Function 'pack crate' fills JSON Path 'marks.top' with Body Template 'up {care}'.
Function 'pack crate' fills JSON Path 'slip' with Body Template '{code}{?back}, {care}{/back}'.
Function 'pack crate' fills JSON Path 'hall' with Body Template '12'.
Function 'pack crate' fills JSON Path 'size.width' with Body Number '12'.
Function 'pack crate' fills JSON Path 'size.slack' with Body Number '-0.50'.
Function 'pack crate' fills JSON Path 'size.exact' with Body Truth Value 'true'.
Function 'pack crate' fills JSON Path 'stacked' with Body Truth Value 'false'.
Function 'pack crate' fills JSON Path 'sealed' with Body Template 'true'.
Crate is weighed.
Fact Type 'Crate is weighed' is activated by Predicate 'weigh crate'.
API 'CrateIsWeighed.weigh crate' accepts Object Type 'Crate' as parameter.
Function 'weigh crate' is backed by Federation 'depot'.
Function 'weigh crate' has callback URI '/halls/{hall}/{code}/weight'.
Function 'weigh crate' is called with HTTP Method 'POST'.
Function 'weigh crate' has Query Parameter 'hall' with Parameter Value 'north & east'.
Function 'weigh crate' has Query Parameter 'unit' with Parameter Value 'kg'.
Function 'weigh crate' sends Role 'CrateHasCrateCode.2' to Query Parameter 'code'.
Crate 'seed-crate' has Trace Code 'T-0'.
Crate 'seed-crate' is checked.

Badge 'seed-issued' opens Turnstile 'seed-open'.
Badge 'seed-unissued' opens Turnstile 'seed-shut'.
Badge 'seed-issued' is endorsed.
Badge 'seed-unissued' is endorsed.
Badge 'seed-issued' is issued.
Turnstile 'seed-open' is powered.
Turnstile 'seed-shut' is powered.
"""


class Depot(BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def answer(self, code, data):
        body = self.rfile.read(int(self.headers.get("Content-Length", 0)))
        self.server.calls.append((self.command, self.path, body.decode()))
        self.server.keys.append(self.headers.get("Idempotency-Key"))
        self.server.credentials.append(self.headers.get("Authorization"))
        self.send_response(code)
        self.send_header("Content-Type", "application/json")
        self.end_headers()
        self.wfile.write((data if isinstance(data, str) else json.dumps(data)).encode())

    def do_POST(self):
        code = self.server.codes.pop(0) if self.server.codes else self.server.code
        held = getattr(self.server, "held", None)
        if held is not None:
            # The request is in, and its answer waits until the case lets it go.
            self.rfile.read(int(self.headers.get("Content-Length", 0)))
            self.server.calls.append((self.command, self.path, ""))
            held.wait(60)
            self.close_connection = True
            return
        reports = [{"by": "Ann", "flaws": ["dent"]}, {"by": "Bob", "flaws": []}, {"by": "Eve", "flaws": ["dent", "leak"]}]
        self.answer(code, {"id": "ok-73", "extra": "unwanted", "parts": [], "reports": reports,
                           **getattr(self.server, "found", {})})

    def do_GET(self):
        url = urlsplit(self.path)
        if url.path == "/releases":
            return self.answer(200, [{"id": "d1"}])
        if url.path == "/trays":
            return self.answer(200, self.server.trays)
        if url.path == "/pallets":
            after = parse_qs(url.query).get("after")
            rows = [{"id": "t8", "at": "A8"}] if after else [{"id": "t7", "at": "A7", "keeper": "Ann"}, {"id": "t1", "at": "C3"}]
            return self.answer(200, {"data": rows, "has_more": not after, "next": None if after else "p2"})
        if url.path.startswith("/pages/"):
            return self.answer(200, PAGE.replace("NAME", url.path[len("/pages/"):]))
        if url.path == "/trace":
            return self.answer(200, {} if len(self.server.calls) == 0 else {"trace": "T-9"})
        if url.path == "/bays/b1":
            return self.answer(200, {"id": "b1", "available": True})
        if url.path.startswith("/harbor/"):
            self.server.accepts = self.headers.get("Accept")
            return self.answer(200, self.server.gate) if url.path == "/harbor/HarborGate/g1" else self.answer(404, {})
        if url.path == "/me":
            person, cookie = getattr(self.server, "person", None), self.headers.get("Cookie")
            if cookie is not None:
                self.server.cookies.append(cookie)
                person = self.server.sessions.get(cookie)
            person = getattr(self.server, "people", {}).get(self.headers.get("Authorization"), person)
            return self.answer(200, {"user": person if isinstance(person, dict) else {"id": person}}) if person else self.answer(503, {})
        if url.path != "/lockers":
            return self.answer(404, {})
        query = parse_qs(url.query)
        if query.get("page") == ["2"]:
            doc = {"id": "s2", "tier": "LOW", "label": "Door B", "active": False, "opened": 1798279200}
            more = False
        else:
            doc = self.server.first
            more = "where[id][equals]" not in query
        self.answer(200, {"docs": [doc], "hasNextPage": more, "nextPage": 2 if more else None})

    def do_PATCH(self):
        self.answer(200, {"docs": [{"id": "s1", "tier": "LOW"}], "errors": []})


class Effects(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # Inherit the build directory's access permissions on Windows.
        build = CENSUS.parent.parent.resolve()
        cls.root = build / ("effects-" + os.urandom(12).hex())
        cls.root.mkdir()
        cls.addClassCleanup(cls.cleanup)
        cls.server = HTTPServer(("127.0.0.1", 0), Depot)
        cls.addClassCleanup(cls.server.server_close)
        thread = threading.Thread(target=cls.server.serve_forever, daemon=True)
        thread.start()
        cls.addClassCleanup(cls.server.shutdown)
        cls.url = f"http://127.0.0.1:{cls.server.server_port}"
        # An address nothing listens on until a case does.
        with socket.create_server(("127.0.0.1", 0)) as free:
            cls.yard = free.getsockname()
        package = cls.root / "package"
        package.mkdir()
        (package / "package.json").write_text('{}', encoding="utf-8")
        (package / "trial.md").write_text(
            READINGS.replace("SERVER", cls.url).replace("YARD", f"http://127.0.0.1:{cls.yard[1]}"), encoding="utf-8")
        cls.base = cls.root / "compiled"
        keys = ("SYSTEMROOT", "PATH", "TMP", "TEMP", "WINDIR", "JAVA_HOME")
        cls.env = {k: os.environ[k] for k in keys if k in os.environ}
        cls.env.update(AREST_BASE=str(ROOT / "lambda/base"),
                       AREST_CENSUS=str(CENSUS.with_suffix(".exe") if os.name == "nt" else CENSUS),
                       CENSUS_METAMODEL=str(ROOT / "metamodel"),
                       AREST_MASTER_KEY=os.urandom(32).hex())
        built = subprocess.run([*JAVA, "Compile", package, cls.base], cwd=cls.root, env=cls.env,
                               timeout=180, capture_output=True, encoding="utf-8", errors="replace")
        if built.returncode:
            raise RuntimeError(built.stderr[-1800:] + built.stdout[-500:])

    @classmethod
    def cleanup(cls):
        if cls.root.resolve() != cls.root or cls.root.parent != CENSUS.parent.parent.resolve():
            raise RuntimeError("Unexpected scratch directory")
        shutil.rmtree(cls.root)

    def setUp(self):
        self.server.calls, self.server.keys, self.server.codes, self.server.credentials = [], [], [], []
        self.server.code = 201
        self.server.first = {"id": "s1", "tier": "HIGH", "label": "Door A", "active": True}
        self.store = self.root / self._testMethodName
        shutil.copytree(self.base, self.store)
        self.host = None
        self.addCleanup(self.stop_host)

    def stop_host(self):
        if self.host is not None:
            self.timeout.cancel()
            try:
                self.host.communicate(timeout=10)
            except subprocess.TimeoutExpired:
                self.host.kill()
                self.host.communicate()
            self.host = None

    def rpc(self, method, params):
        # One stdio host per case. All probes go through the public MCP verbs.
        if self.host is None:
            self.host = subprocess.Popen([*HOSTS[HOST], self.store], cwd=self.root,
                                         env={**self.env, **durable(HOST, self.store)},
                                         stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                         stderr=subprocess.PIPE, encoding="utf-8", errors="replace")
            self.timeout = threading.Timer(180 * PATIENCE, self.host.kill)
            self.timeout.start()
        msg = {"jsonrpc": "2.0", "id": 1, "method": method, "params": params}
        self.host.stdin.write(json.dumps(msg) + "\n")
        self.host.stdin.flush()
        reply = self.host.stdout.readline()
        if not reply:
            self.fail(self.host.stderr.read()[-1800:] or "Host closed stdout")
        response = json.loads(reply)
        self.assertIn("result", response, response)
        return response["result"]

    def call(self, verb, *args):
        result = self.rpc("tools/call", {"name": verb, "arguments": {"args": args}})
        self.assertFalse(result["isError"], result)
        return json.loads(result["content"][0]["text"])

    def facts(self, subject):
        return dict(self.call("get", subject))

    def test_inherited_population(self):
        membership = "ObjectTypeInstanceIsInstanceOfObjectType"
        # One inherited predicate, retaining the actual noun of each assertion.
        for subject, noun, predicate, value in [
            ("GET", "HTTP Method", "FunctionHasName", "GET"),
            ("UC", "Constraint Type", "FunctionHasName", "Uniqueness"),
            ("userDefined", "Data Type Group", "FunctionHasName", "User Defined"),
            ("trial", "Domain", "FunctionHasDescription", "A parcel dispatched to a local depot."),
            ("fetch", "Fetcher", "FunctionHasDefinitionOrigin", "registered"),
            ("reflect:schema", "Fetcher", "FunctionHasDefinitionOrigin", "compiled"),
            ("reflection", "Connector", "FunctionIsBackedByFederation", "lambda"),
        ]:
            facts = self.facts(subject)
            self.assertIn([subject, value], facts[predicate])
            for t in (noun, "Object Type Instance", "Function"):
                self.assertIn([subject, t], facts[membership])
        self.assertIn(["GET", "Predicate"], self.facts("GET")[membership])
        [[_, description]] = self.facts("drive")["FunctionHasDescription"]
        self.assertIn("asserts the answer's rows", description)
        self.assertTrue(description.endswith("as any write."))

    def test_population(self):
        # The declaration facts themselves must survive the ordinary model checks.
        [[warnings, unmet]] = self.call("validate")
        self.assertEqual(warnings, "warnings")
        self.assertEqual([name for name, _ in unmet], [
            "It is obligatory that each Connector fetches with some Fetcher.",
            "It is obligatory that each Object Type is used.",
            "It is obligatory that if some State Machine Definition is for some Object Type then some Status is terminal"
            " in that State Machine Definition.",
            "It is forbidden that some Federation reaches into some CIDR Block."])
        self.assertEqual(self.call("verify"), "T")
        link = "ObjectTypeIsASubtypeOfFunction"
        desc = dict(self.call("describe", link))
        self.assertEqual({ot for ot, _ in desc["ObjectTypePlaysRole"]}, {"Object Type", "Function"})
        self.assertIn("Object Type is a subtype of Function", dict(desc["ReadingHasText"]).values())
        self.assertNotIn(link, {t for t, _, _ in self.call("rmap")})
        self.assertIn(["tell depot", "DispatchConcernsParcel"],
                      self.facts("tell depot")["FunctionReachesItsSubjectThroughFactType"])
        self.assertIn(["DispatchConcernsParcel.1"],
                      self.facts("DispatchConcernsParcel.1")["RoleIsFunctional"])

    def test_independent_reference(self):
        cells = dict(self.call("declarations"))
        independent = cells["ObjectTypeIsIndependent"]
        self.assertIn(["Campus"], independent)
        self.assertIn(["Early Enrollment"], independent)
        self.assertNotIn(["Final Enrollment"], independent)
        implied = dict(cells["ObjectTypeImpliesMandatoryConstraint"])
        self.assertNotIn("Campus", implied)
        self.assertNotIn("Early Enrollment", implied)
        by_role = {role: noun for noun, role in cells["ObjectTypePlaysRole"]}
        spans = cells["ConstraintSpan"]
        for noun, constraint in implied.items():
            self.assertEqual({by_role[role] for c, role in spans if c == constraint}, {noun})
        self.assertEqual({r for c, r in spans if c == implied["Final Enrollment"]},
                         {"FinalEnrollmentHasResult.1", "FinalEnrollmentHasAlternateSubject.1"})
        self.assertEqual({r for c, r in spans if c == implied["Visitor"]},
                         {"VisitorIsInvited.1", "ParcelAwaitsVisitor.2"})
        types = dict(cells["FactTypeHasDeclarationOrder"])
        self.assertIn("ObjectTypeIsIndependent", types)
        self.assertNotIn("CampusIsIndependent", types)
        self.assertNotIn("FactJoinsFact", types)
        tables = self.call("rmap")
        self.assertIn(["Campus", ["Campus"], ["Campus"]], tables)
        self.assertNotIn("FactJoinsFact", {name for name, _, _ in tables})
        self.assertIn(["Campus"], dict(self.call("describe", "ParcelVisitsCampus"))["ObjectTypeIsIndependent"])
        self.assertEqual(self.call("create", [["Campuz", "unknown"]])[0], "refused")

        campus = "campus-west"
        instance = "ObjectTypeInstanceIsInstanceOfObjectType"
        result = self.call("create", [["Campus", campus]])
        self.assertEqual(result[0], "committed", result)
        uri = (self.store / "store.db").as_uri() + "?mode=ro"
        with closing(sqlite3.connect(uri, uri=True)) as db:
            self.assertEqual([(r[1], r[5]) for r in db.execute('PRAGMA table_info("Campus")')],
                             [("Campus", 1)])
            self.assertEqual(db.execute('SELECT * FROM "Campus"').fetchall(), [(campus,)])

        # A visit supplies the same filing as the entered identifier.
        visit = "ParcelVisitsCampus"
        parcel = "parcel-west"
        result = self.call("assert", [[visit, parcel, campus]])
        self.assertEqual(result[0], "committed", result)
        self.assertIn([parcel, campus], self.facts(campus)[visit])
        result = self.call("retract", [["Parcel", parcel], [visit, campus]])
        self.assertEqual(result[0], "committed", result)
        facts = self.facts(campus)
        self.assertNotIn(visit, facts)
        self.assertIn([campus, "Campus"], facts[instance])
        with closing(sqlite3.connect(uri, uri=True)) as db:
            self.assertEqual(db.execute('SELECT * FROM "Campus"').fetchall(), [(campus,)])
        result = self.call("retract", [["Campus", campus]])
        self.assertEqual(result[0], "committed", result)
        self.assertNotIn(instance, self.facts(campus))
        with closing(sqlite3.connect(uri, uri=True)) as db:
            self.assertEqual(db.execute('SELECT * FROM "Campus"').fetchall(), [])

    def test_reference_of_a_subtype(self):
        # What plays the role of a subtype is an instance of the independent type too, so it has a reference of its own.
        # The store keeps the type it plays the role of, and the other follows from that.
        instance, role, thing = "ObjectTypeInstanceIsInstanceOfObjectType", "DepotSuppliesSatelliteCampus", "campus-annex"
        uri = (self.store / "store.db").as_uri() + "?mode=ro"

        def held():
            with closing(sqlite3.connect(uri, uri=True)) as db:
                kept = db.execute(f'SELECT "ObjectType" FROM "{instance}.own" WHERE "ObjectTypeInstance" = ?', (thing,))
                refs = db.execute('SELECT * FROM "Campus" WHERE "Campus" = ?', (thing,))
                return [row[0] for row in kept], refs.fetchall()

        supplied = [role, "depot-1", thing]
        result = self.call("assert", [supplied])
        self.assertEqual(result[0], "committed", result)
        both = [[thing, "Campus"], [thing, "Satellite Campus"]]
        self.assertCountEqual(self.facts(thing)[instance], both)
        self.assertCountEqual([row[1:] for row in result[1] if row[:2] == [instance, thing]], both)
        self.assertEqual(held(), (["Satellite Campus"], [(thing,)]))
        # What follows is withdrawn with what it follows from, and not by itself.
        refused = self.call("retract", [["Campus", thing], [instance, "Campus"]])
        self.assertEqual(refused, ["refused", [["subtype: each Satellite Campus is an instance of Campus", [thing]]]])
        self.assertCountEqual(self.facts(thing)[instance], both)
        # An instance of the independent type outlives its last role, and then has a row for that type.
        self.assertEqual(self.call("retract", [["Depot", "depot-1"], [role, thing]])[0], "committed")
        self.assertEqual(self.facts(thing)[instance], [[thing, "Campus"]])
        self.assertEqual(held(), (["Campus"], [(thing,)]))
        # Stated as one type and in a role of the other, it has a row for each, and the reference goes with the last.
        self.assertEqual(self.call("assert", [supplied])[0], "committed")
        self.assertEqual((sorted(held()[0]), held()[1]), (["Campus", "Satellite Campus"], [(thing,)]))
        self.assertEqual(self.call("verify"), "T")
        self.assertEqual(self.call("retract", [["Depot", "depot-1"], [role, thing]])[0], "committed")
        self.assertEqual(held(), (["Campus"], [(thing,)]))
        self.assertEqual(self.call("retract", [["Campus", thing]])[0], "committed")
        self.assertNotIn(instance, self.facts(thing))
        self.assertEqual(held(), ([], []))

    def test_row_of_three_roles(self):
        # Beside the id, a row says the values of the other roles in their order.
        role, depot, *others = "DepotStoresExtraCodeOnShelfCode", "depot-row", "coil", "top"
        for verb, stands in ("create", True), ("retract", False), ("replace", True), ("retract", False):
            result = self.call(verb, [["Depot", depot], [role, *others]])
            self.assertEqual(result[0], "committed", result)
            self.assertEqual(self.facts(depot).get(role, []), [[depot, *others]] if stands else [])

    def test_implied_mandatory(self):
        instance = "ObjectTypeInstanceIsInstanceOfObjectType"
        result = self.call("assert", [[instance, "visitor-alone", "Visitor"]])
        self.assertEqual(result[0], "refused", result)
        self.assertEqual([name for name, _ in result[1]],
                         ["For each Visitor, that Visitor is invited or some Parcel awaits that Visitor."], result)
        self.assertNotIn(instance, self.facts("visitor-alone"))
        # Either the unary or the second role of the binary suffices.
        for visitor, role in [
            ("visitor-invited", ["VisitorIsInvited", "visitor-invited"]),
            ("visitor-awaited", ["ParcelAwaitsVisitor", "parcel-waiting", "visitor-awaited"]),
        ]:
            result = self.call("assert", [[instance, visitor, "Visitor"], role])
            self.assertEqual(result[0], "committed", result)
            self.assertIn([visitor, "Visitor"], self.facts(visitor)[instance])

    def test_last_instance_membership(self):
        # User is a subtype of Object Type Instance. Only the second role
        # of this fact names the user whose last filing we try to withdraw.
        membership = "ObjectTypeInstanceIsInstanceOfObjectType"
        relation = "ObjectTypeInstanceIsCreatedByUser"
        subject, creator = "created-instance", "creator-1"
        row = [relation, subject, creator]
        self.assertEqual(self.call("assert", [row])[0], "committed")
        key = ["User", creator]
        before = self.facts(creator)
        types = ("User", "Object Type Instance", "Function")
        self.assertCountEqual(before[membership], [[creator, noun] for noun in types])
        # That a user is an instance of the others follows, so neither can be withdrawn while they are a user.
        refused = self.call("retract", [key, *[[membership, noun] for noun in types[1:]]])
        self.assertEqual(refused[0], "refused", refused)
        self.assertCountEqual(refused[1], [[f"subtype: each User is an instance of {noun}", [creator]]
                                           for noun in types[1:]])
        self.assertEqual(self.facts(creator), before)
        # That they are a user follows from the fact that names them as one.
        refused = self.call("retract", [key, *[[membership, noun] for noun in types]])
        self.assertEqual(refused, ["refused", [
            ["role: each object that plays a role of User is an instance of User", [row]]]])
        self.assertEqual(self.facts(creator), before)
        # Removing the actual fact too leaves no orphaned participant.
        result = self.call("retract", [["Object Type Instance", subject], [relation, creator]])
        self.assertEqual(result[0], "committed", result)
        self.assertNotIn(membership, self.facts(creator))

    def test_membership_that_a_role_gives(self):
        # Whoever plays a role of a type is an instance of it, so that is withdrawn with the facts that say so and not
        # by itself, whether the type is independent or not.
        instance, visit, parcel, campus = ("ObjectTypeInstanceIsInstanceOfObjectType", "ParcelVisitsCampus",
                                           "parcel-named", "campus-named")
        self.assertEqual(self.call("assert", [[visit, parcel, campus]])[0], "committed")
        for noun, thing in ("Parcel", parcel), ("Campus", campus):
            before = self.facts(thing)
            refused = self.call("retract", [[noun, thing], [instance, noun]])
            self.assertEqual(refused, ["refused", [
                [f"role: each object that plays a role of {noun} is an instance of {noun}", [[visit, parcel, campus]]]]])
            self.assertEqual(self.facts(thing), before)
        gone = self.call("retract", [["Parcel", parcel], [visit, campus], [instance, "Parcel"]])
        self.assertEqual(gone[0], "committed", gone)
        self.assertEqual(self.facts(parcel), {})
        # An independent object is there without a fact, and is withdrawn by itself then.
        self.assertEqual(self.facts(campus), {instance: [[campus, "Campus"]]})
        self.assertEqual(self.call("retract", [["Campus", campus], [instance, "Campus"]])[0], "committed")
        self.assertEqual(self.facts(campus), {})

    def test_signed_membership_impact(self):
        # replace always takes the signed path, including an initial insertion.
        key = "shared-entry"
        code, signed = "ManifestHasParcelCode", "AirManifestIsSigned"
        membership = "ObjectTypeInstanceIsInstanceOfObjectType"
        early = [["Early Enrollment", key], ["EarlyEnrollmentHasStudent", "s"],
                 ["EarlyEnrollmentHasSubject", "math"]]
        self.assertEqual(self.call("replace", early[:2])[0], "refused")
        self.assertEqual(self.call("replace", early)[0], "committed")
        # Filing the subtype also requires the supertype's witness. The
        # mandatory role does not supersede its participation test, which is
        # answered with the same sentence, and what is alike is told once.
        manifest = [["Manifest", key], [signed, "T"]]
        before = self.facts(key)
        missing = self.call("replace", manifest)
        self.assertEqual(missing[0], "refused", missing)
        self.assertEqual([name for name, _ in missing[1]], ["Each Manifest has exactly one Parcel Code."] * 2, missing)
        self.assertTrue(any(w[0] == "Manifest participates" for _, ws in missing[1] for w in ws if len(w) == 2), missing)
        self.assertEqual(self.facts(key), before)
        self.assertEqual(self.call("replace", manifest + [[code, "one"]])[0], "committed")
        witness = [manifest[0], [code, "two"]]
        self.assertEqual(self.call("replace", witness)[0], "committed")
        self.assertEqual(self.call("retract", witness), missing)
        after = self.facts(key)
        self.assertEqual(after[code], [[key, "two"]])
        for noun in ("Air Manifest", "Manifest", "Early Enrollment"):
            self.assertIn([key, noun], after[membership])
        self.assertEqual(self.call("retract", early[:1])[0], "committed")
        self.assertNotIn([key, "Early Enrollment"], self.facts(key)[membership])
        self.assertEqual(self.call("verify"), "T")

        # Reproduce the refused candidate only in this disposable database.
        # Full validation must return the same ordered list.
        self.stop_host()
        with closing(sqlite3.connect(self.store / "store.db")) as db:
            db.execute('UPDATE "Manifest" SET "ManifestHasParcelCode" = NULL WHERE "Manifest" = ?', (key,))
            db.commit()
        self.assertEqual([told for told in self.call("validate") if told[0] != "warnings"], missing[1])

    def test_independent_compound(self):
        # The same Student and Subject identify both enrollments.
        early = [["EarlyEnrollmentHasStudent", "early-1", "student-a"],
                 ["EarlyEnrollmentHasSubject", "early-1", "subject-a"]]
        final = [["FinalEnrollmentHasStudent", "final-1", "student-a"],
                 ["FinalEnrollmentHasSubject", "final-1", "subject-a"]]
        result = self.call("assert", early[:1])
        self.assertEqual(result[0], "refused", result)
        self.assertEqual({name for name, _ in result[1]}, {"Each Early Enrollment has some Subject."}, result)
        result = self.call("assert", early)
        self.assertEqual(result[0], "committed", result)
        self.assertNotIn("EarlyEnrollmentHasResult", self.facts("early-1"))
        # What the reference scheme abbreviates is said in full where a write breaks it.
        result = self.call("assert", [[k, "early-2", v] for k, _, v in early])
        self.assertEqual(result[0], "refused", result)
        self.assertEqual([name for name, _ in result[1]], [
            "For each Student and Subject, at most one Early Enrollment has that Student and has that Subject."], result)
        result = self.call("assert", final)
        self.assertEqual(result[0], "refused", result)
        self.assertEqual([name for name, _ in result[1]],
                         ["Each Final Enrollment has some alternate- Subject or has some Result."], result)
        result = self.call("assert", final + [["FinalEnrollmentHasResult", "final-1", "pass"]])
        self.assertEqual(result[0], "committed", result)
        self.assertEqual(self.facts("final-1")["FinalEnrollmentHasResult"], [["final-1", "pass"]])
        # The typing relation precedes the two identifier columns in the
        # declaration order. A whole-object withdrawal must empty the table.
        result = self.call("retract", [["Early Enrollment", "early-1"]])
        self.assertEqual(result[0], "committed", result)
        uri = (self.store / "store.db").as_uri() + "?mode=ro"
        with closing(sqlite3.connect(uri, uri=True)) as db:
            self.assertEqual(db.execute('SELECT * FROM "EarlyEnrollment"').fetchall(), [])

    def test_spoken_roles(self):
        # This alternate rotates three arguments. Reversing the tuple would be wrong.
        key = "RoleHasPositionInReading"
        fact = ["FactTypeHasRole.2", "2", "FactTypeHasRole.primary"]
        spoken = dict(self.call("say", key, fact))
        self.assertEqual(spoken[key + ".primary"],
                         ["Role", fact[0], "has Position", fact[1], "in Reading", fact[2]])
        self.assertEqual(spoken[key + ".alt.1"],
                         ["Reading", fact[2], "has Role", fact[0], "at Position", fact[1]])
        # The same player participates twice, through two distinct role identities.
        key = "StatusLeadsToStatusInStateMachineDefinition"
        spoken = dict(self.call("say", key, ["packed", "released", "dispatch work"]))
        self.assertEqual(spoken[key + ".primary"],
                         ["Status", "packed", "leads to Status", "released",
                          "in State Machine Definition", "dispatch work"])

    def test_describe(self):
        tools = [t["name"] for t in self.rpc("tools/list", {})["tools"]]
        for op in ("describe", "declarations", "get", "synthesize", "nav", "rmap"):
            self.assertEqual(tools.count(op), 1, tools)
        self.assertEqual(self.call("describe", "not a declaration"), [])
        links = dict(self.call("describe", ""))["links"]
        self.assertIn(["declarations", []], links)
        ft = "DispatchConcernsParcel"
        self.assertIn(["describe", [ft]], links)
        self.stop_host()
        d = dict(self.call("describe", ft))
        role = next(r for ot, r in d["ObjectTypePlaysRole"] if ot == "Dispatch")
        self.assertIn([ft, role], d["FactTypeHasRole"])
        texts = dict(d["ReadingHasText"])
        [[primary]] = d["ReadingIsPrimary"]
        self.assertEqual(texts[primary], "Dispatch concerns Parcel")
        [inverse] = [r for r, t in texts.items() if t == "Parcel receives Dispatch"]
        self.assertIn([role, "1", primary], d["RoleHasPositionInReading"])
        self.assertIn([role, "2", inverse], d["RoleHasPositionInReading"])
        [uc] = [c for c, kind in d["ConstraintIsOfConstraintType"] if kind == "UC"]
        self.assertEqual([r for c, r in d["ConstraintSpan"] if c == uc], [role])
        self.assertIn([uc + "." + role, "1"], d["ConstraintSpanHasPosition"])
        self.assertIn([uc + "." + role, "1"], d["ConstraintSpanHasSequenceNumber"])
        # A Dispatch and a Parcel each have a Status once they are there, so neither owes another role. An App does.
        self.assertEqual(d.get("ObjectTypeImpliesMandatoryConstraint", []), [])
        app = dict(self.call("describe", "AppHasFormFactor"))
        [[player, mandatory]] = app["ObjectTypeImpliesMandatoryConstraint"]
        self.assertEqual(player, "App")
        [owed] = [r for p, r in app["ObjectTypePlaysRole"] if p == "App"]
        self.assertIn([mandatory, owed], app["ConstraintSpan"])
        self.assertIn([mandatory, "MC"], app["ConstraintIsOfConstraintType"])
        self.assertIn([uc, "UC"], d["ConstraintIsOfConstraintType"])
        self.assertIn([uc, "Alethic"], d["ConstraintHasModalityOfModalityType"])
        self.assertIn(["synthesize", [role]], d["links"])
        self.assertIn(["get", [inverse]], d["links"])
        self.assertIn(["Constraint", uc, "spans Role", role], self.call("synthesize", role)[0])
        self.assertIn([inverse, "p" + ft], self.facts(inverse)["ReadingIsUsedByPredicate"])
        self.assertEqual(dict(self.call("say", ft, ["d", "p"])), {
            primary: ["Dispatch", "d", "concerns Parcel", "p"],
            inverse: ["Parcel", "p", "receives Dispatch", "d"],
        })
        self.assertEqual(self.call("say", ft, ["d"]), [])
        self.assertEqual(self.call("say", "unknown", ["d"]), [])

    def test_subject_reads(self):
        # What is said of one subject is read by the roles it plays, so records of others change neither how often the
        # store is asked nor how much it answers.
        subject, text, rank = "read-0", "PieceHasPieceText", "PieceHasPieceRank"
        questions = [("get", [subject]), ("synthesize", [subject]), ("orient", [subject])]

        def pieces(numbers):
            rows = [[ft, f"read-{n}", f"{ft} {n}"] for n in numbers for ft in (text, rank)]
            self.assertEqual(self.call("assert", rows)[0], "committed")

        def ask():
            answers, cost = [], []
            for verb, args in questions:
                answer, reads = self.profiled_call(verb, args)
                answers.append(answer)
                cost.append((len(reads), sum(int(line.split()[3]) for line in reads)))
            return answers, cost

        pieces([0])
        few, small = ask()
        self.assertEqual(dict(few[0])[text], [[subject, f"{text} 0"]])
        self.assertIn(["Piece", subject, "has Piece Text", f"{text} 0"], few[1][0])
        pieces(range(1, 65))
        many, large = ask()
        self.assertEqual(many, few)
        self.assertEqual(large, small)

        # A question without a subject is answered by the collections, each with the link to its rows, and reads none.
        for verb in ("schema", "propose", "cells"):
            answer, _ = self.profiled_call(verb, [], reading=False)
            self.assertNotIn(subject, json.dumps(answer), verb)
        cells = self.call("cells")
        self.assertEqual(self.call("ask", []), cells)
        verb, args = dict(cells)[text]
        [[ft, rows]] = self.call(verb, *args)
        self.assertEqual((ft, len(rows)), (text, 65))
        self.assertIn([subject, f"{text} 0"], rows)

    def test_implications(self):
        target = "ParcelIsLabelled"
        sample = [["ParcelIsSorted", "box"]]
        missing = [[target, "box"]]
        [[c, action, rows]] = self.call("consequences", target, sample)
        self.assertEqual((action, rows), ("fill", missing))
        self.assertEqual(self.call("consequences", target, sample + missing), [[c, "fill", []]])
        desc = dict(self.call("describe", target))
        self.assertEqual(desc["FactTypeHasDerivationMode"], [[target, "derived-and-stored"]])
        self.assertIn(["consequences", [target, []]], desc["links"])
        self.assertIn([c, "SS"], desc["ConstraintIsOfConstraintType"])
        self.assertIn([c, "1"], desc["SetComparisonConstraintHasArgumentLength"])
        slot = c + "." + target + ".1"
        self.assertIn([slot, "2"], desc["ConstraintSpanHasSequenceNumber"])
        self.assertIn([slot, "1"], desc["ConstraintSpanHasPosition"])
        [[rule, _]] = self.facts(c)["DerivationRuleIsProvidedByConstraint"]
        self.assertEqual(self.facts(rule)["DerivationRuleProducesFactType"], [[rule, target]])
        self.assertNotIn("ParcelIsSorted", self.facts("box"))
        self.assertEqual(self.call("assert", sample)[0], "committed")
        self.assertEqual(self.facts("box")[target], [["box"]])
        row = [["Parcel", "box"], ["ParcelIsSorted", "true"]]
        self.assertEqual(self.call("retract", row)[0], "committed")
        self.assertNotIn(target, self.facts("box"))
        check = "ParcelIsSealed"
        scan = [["ParcelIsScanned", "box"]]
        [[_, action, rows]] = self.call("consequences", check, scan)
        self.assertEqual((action, rows), ("check", [[check, "box"]]))
        self.assertEqual(self.call("assert", scan)[0], "refused")
        self.assertNotIn("ParcelIsScanned", self.facts("box"))
        self.assertEqual(self.call("assert", scan + rows)[0], "committed")
        self.assertEqual(self.server.calls, [])

    def test_http_navigation(self):
        key = "D/42 + O'Neil #1 β"
        ft = "DispatchConcernsParcel"
        siblings = ["gate-02", "gate-2", "gate-10", "gate-99999999999999999999", "gate-100000000000000000000"]
        rows = [[ft, k, "box-" + k] for k in reversed(siblings)]
        self.assertEqual(self.call("assert", [[ft, key, "box"], [ft, "other", "bag"], *rows])[0], "committed")
        tool = dict(self.call("resource", ["Dispatch", key]))
        self.assertEqual(tool["actions"], self.call("actions", key))
        self.assertIn("release parcel", [dict(a)["transition"] for a in tool["actions"]])
        self.assertEqual(dict(tool["facts"])[ft], [[key, "box"]])
        self.assertIn(["Parcel", "box"], [path for _, path in tool["references"]])
        spoken = self.call("say", ft, [key, "box"])
        self.assertIn(spoken, tool["readings"])
        a, b, detail_key, pop = ["master", "a"], ["master", "b"], ["detail", ""], ["popover", ""]
        home, other = ["home", [], "T"], ["other", ["Piece"], "T"]
        item = ["item", ["Dispatch", key], "F"]
        above = ["alert", ["Dispatch", "other"], "F"]
        slots = [[a, [home]], [b, [other]], [detail_key, [item, home]], [pop, [above, home]]]
        switch = ["a", slots, "tab", "", "b", [], "F", []]
        switched = self.call("panes", *switch)
        self.assertEqual(switched[:3], ["accepted", "b", [[a, [home]], [b, [other]],
                                                          [detail_key, [home]], [pop, [home]]]])
        self.assertIn([a, home], switched[3])
        self.assertIn([b, other], switched[4])
        self.assertEqual(self.call("panes", *switch[:-1], [[pop, above]]), ["vetoed", "a", slots, [], []])
        single = ["a", [[a, [above, item, home]]], "show", "detail", "", item, "F", []]
        shown = self.call("panes", *single)
        self.assertEqual(shown[2], [[a, [item, home]]])
        self.assertEqual(self.call("panes", *single[:5], above, "T", [])[2], [[a, [above, home]]])
        self.assertEqual(self.call("panes", "a", shown[2], "back", "master", "", [], "F", [])[2],
                         [[a, [home]]])
        self.stop_host()
        web = subprocess.Popen([*HOSTS[HOST], self.store, "--http", "0"], cwd=self.root,
                               env={**self.env, **durable(HOST, self.store)},
                               stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, encoding="utf-8", errors="replace")
        timeout = threading.Timer(90 * PATIENCE, web.kill)
        timeout.start()
        try:
            port = next((int(line.rsplit(":", 1)[1]) for line in web.stderr if "HTTP on 127.0.0.1:" in line), None)
            self.assertIsNotNone(port)

            def fetch(path, status=200, method="GET", data=None, **headers):
                url = "/" + "/".join(quote(v, safe="") for v in path)
                with closing(HTTPConnection("127.0.0.1", port, timeout=25 * PATIENCE)) as conn:
                    conn.request(method, url, json.dumps(data) if data is not None else None, headers)
                    response = conn.getresponse()
                    body = response.read().decode()
                    self.assertEqual(response.status, status, (url, body[:200]))
                    self.assertEqual(response.getheader("Cache-Control"), "no-store")
                    return body if response.getheader("Content-Type").startswith("text/html") else json.loads(body)

            root = fetch([])
            # A collection another one leads to is not among the first page's, and is still at its own address.
            self.assertNotIn("Dispatch", dict(root["links"]))
            collection = fetch(["Dispatch"])
            self.assertEqual([k for k, _ in collection["links"] if k.startswith("gate-")], siblings)
            address = dict(collection["links"])[key]
            self.assertEqual(fetch(address), tool)
            self.assertIn('name="arest-base"', fetch(address, Accept="text/html"))
            spans = fetch(["ConstraintSpan"])
            branch = fetch(dict(spans["links"])["FactTypeHasRole.uc.1"])
            self.assertEqual(branch["kind"], "prefix")
            leaf = fetch(dict(branch["links"])["FactTypeHasRole.2"])
            self.assertEqual(leaf["kind"], "fact")
            self.assertEqual(leaf["facts"], [["ConstraintSpan", [["FactTypeHasRole.uc.1", "FactTypeHasRole.2"]]]])
            for path in (["Unknown"], ["Dispatch", "missing"], address + ["extra"], ["ConstraintSpan", "missing"]):
                fetch(path, 404)
            fetch(address, 405, "DELETE")
            fetch(["assert"], 405, "POST", [[ft, "bad", "write"]])
            fetch([], 403, Origin="https://example.invalid")
            fetch(["navigate"], 400, "POST", [])
            fetch(["panes"], 400, "POST", [])
            fetch(["panes"], 400, "POST", ["a", slots + [slots[0]], *switch[2:]])
            self.assertEqual(fetch(["panes"], 200, "POST", switch), switched)
            controls = ["render:" + n for n in ["button", "listview", "sectionheader", "richcontentcell",
                                                "label", "textbox", "alert"]]
            frame = [[], address, [["master", 320], ["detail", 640]], controls, [], [], []]
            panes = fetch(["navigate"], 200, "POST", frame)
            self.assertEqual(panes[1], [["FormFactor", "split-view"]])
            self.assertEqual(panes[3:], [[], []])
            detail = dict(panes[2])["detail"]
            master = dict(panes[2])["master"]
            self.assertEqual(dict(panes[0]), {"master": [[], ["Dispatch"]], "detail": [address]})
            self.assertEqual(dict(detail[0][5])["Layout"], "Flow")
            self.assertEqual(dict(detail[0][5])["Path"], address)
            self.assertEqual(dict(detail[0][5])["StackID"], "Dispatch/2")
            self.assertEqual(dict(master[0][5])["BackTitle"], "Collections")
            self.assertEqual(dict(master[0][5])["BackLink"], [[]])
            # The list that the entry was opened from stands beside it, so nothing is left to go back to on its side.
            self.assertEqual((dict(detail[0][5])["BackTitle"], dict(detail[0][5])["BackLink"]), ("", []))
            selected = [dict(r[5])["NavigationLink"] for r in master if dict(r[5]).get("Selected") == "true"]
            self.assertEqual(selected, [address])
            self.assertEqual([dict(r[5])["Title"] for r in master if r[0] == "button"],
                             [label for label, path in collection["links"] + collection["references"]])
            self.assertIn("release parcel", str(detail))
            # Same address and paired controls, with a different width and pane mode.
            single = fetch(["navigate"], 200, "POST", [[], address, [["master", 400]], controls, [], [], []])
            compact = dict(single[2])["master"]
            self.assertEqual(dict(single[0])["master"], [[], ["Dispatch"], address])
            for screen, width in ((detail, 640), (compact, 400)):
                self.assertEqual(screen[0][:5], ["listview", 0, 0, width, 60 * (len(screen) - 1)])
                for i, row in enumerate(screen[1:]):
                    self.assertEqual(row[1:5], [8, 4 + 60 * i, width - 16, 52])
            self.assertEqual([(r[0], r[5]) for r in detail[1:]], [(r[0], r[5]) for r in compact[1:]])
            back = dict(compact[0][5])
            self.assertEqual((back["BackTitle"], back["BackLink"]), ("Dispatch", ["Dispatch"]))
            frame[1], frame[2] = [[]], [["master", 400]]
            first = str(fetch(["navigate"], 200, "POST", frame[:-1])[2])
            self.assertTrue(all(label in first for label, _ in root["links"]))
            self.assertEqual(fetch(address), tool)
            offers = {dict(a)["transition"]: dict(a) for a in tool["actions"]}
            check = offers["check parcel"]
            group = [dict(r[5]) for r in compact if dict(r[5]).get("SubmitGroup") == "check parcel"]
            self.assertEqual([p["SubmitKey"] for p in group if "SubmitKey" in p], ["1"])
            self.assertEqual([p["NavigationLink"] for p in group if p.get("Action") == "Submit"],
                             [[check["submit"]]])
            self.assertEqual(check["fields"], [["1", "Clerk Code"]])
            self.assertEqual(check["role"], 2)
            endpoint, *bound = check["submit"]
            self.assertEqual(bound, [*address, "check parcel"])
            send = [*bound, [["1", "Ada"]]]
            headers = {"Content-Type": "application/json"}
            fetch([endpoint], 415, "POST", send)
            fetch([endpoint], 403, "POST", send, Origin="https://example.invalid", **headers)
            fetch([endpoint], 400, "POST", [*bound, [["1", ["injected"]]]], **headers)
            fetch([endpoint], 409, "POST", ["Parcel", key, "check parcel", []], **headers)
            fetch([endpoint], 409, "POST", [*address, "DispatchIsReleased", []], **headers)
            for fields in ([], [["2", "Ada"]], [["1", "Ada"], ["1", "Bob"]]):
                refused = fetch([endpoint], 422, "POST", [*bound, fields], **headers)
                self.assertEqual(refused["outcome"], "refused")
            self.assertEqual(fetch(address), tool)
            frame[1] = [check["submit"], ["1", "Ada"]]
            fetch(["navigate"], 415, "POST", frame)
            # A refused action supplies server feedback before pairing.
            refusal = fetch(["navigate"], 422, "POST",
                            [[], [check["submit"]], frame[2], controls[:-1], [], []], **headers)
            self.assertIn("alert", refusal[3])
            self.assertEqual(dict(refusal[4][1])["Outcome"], "refused")
            updated = fetch(["navigate"], 200, "POST", frame, **headers)
            self.assertEqual(updated[3], [])
            self.assertEqual(updated[4][0], "alert")
            self.assertEqual(dict(updated[4][1]), {"Outcome": "committed",
                                                    "Title": "Transition completed",
                                                    "Message": "check parcel",
                                                    "Target": address,
                                                    "State": "checked"})
            self.assertNotIn("check parcel", str(updated[2]))
            stale_screen = fetch(["navigate"], 409, "POST", frame, **headers)
            self.assertEqual(dict(stale_screen[4][1])["Outcome"], "unavailable")
            refreshed = fetch(["navigate"], 200, "POST", [[], address, frame[2], controls, [], []])
            self.assertEqual(refreshed[4], [])
            stale = fetch([endpoint], 409, "POST", send, **headers)
            self.assertEqual(stale["outcome"], "stale")
            self.assertEqual(stale["actions"], [])
            self.assertEqual(stale["state"], "checked")
            other = fetch(["Dispatch", "other"])
            release = next(dict(a) for a in other["actions"] if dict(a)["transition"] == "release parcel")
            verb, *args = release["submit"]
            updated = fetch([verb], 200, "POST", [*args, []], **headers)
            self.assertEqual((updated["state"], updated["outcome"]), ("released", "committed"))
            self.assertEqual(updated["actions"], [])
            # Use the current offer and the post-commit resource for the receipt.
            gate = ["Turnstile", "seed-shut"]
            for value, word in [("", "off"), ("T", "on")]:
                update = next(dict(c) for c in fetch(gate)["commands"] if dict(c)["operation"] == "update")
                save = [update["submit"], ["TurnstileIsPowered", value]]
                screen = fetch(["navigate"], 200, "POST", [[], save, frame[2], controls, [], []], **headers)
                notice = dict(screen[4][1])
                self.assertEqual(notice["Outcome"], "committed")
                self.assertEqual(notice["Target"], gate)
                self.assertEqual(notice["Message"], "Turnstile is powered — " + word)
                self.assertEqual(notice["State"], "latched")
            self.assertEqual(self.server.calls, [])
        finally:
            timeout.cancel()
            if web.poll() is None:
                web.terminate()
            web.communicate(timeout=10)

    def assert_docket(self, key, status, *, take=(), reach=(), passed=(), owed=()):
        facts = self.facts(key)
        self.assertEqual(facts["ObjectTypeInstanceIsCurrentlyInStatus"], [[key, status]])
        for name, values in (("ObjectTypeInstanceMayTakeTransition", take),
                             ("ObjectTypeInstanceMayReachStatus", reach),
                             ("ObjectTypeInstanceHasPassedTransition", passed)):
            self.assertCountEqual(facts.get(name, []), [[key, v] for v in values], name)
        self.assertCountEqual(facts.get("PredicateIsOwedForObjectTypeInstance", []), [[v, key] for v in owed])
        self.assertCountEqual([dict(a)["transition"] for a in self.call("actions", key)], take)

    def menu(self, *path):
        doc = dict(self.call("resource", list(path)))
        return {dict(c)["operation"]: dict(c) for c in doc["commands"]}

    def submit_form(self, command, values=None):
        fields = [[k, (values or {}).get(k, original)] for k, _, original, _ in command["fields"]]
        return dict(self.call(*command["submit"], fields))

    def profiled_submit(self, link, fields):
        # Isolate a single submit, including all resource reads.
        doc, reads = Effects.profiled_call(self, link[0], [*link[1:], fields])
        return dict(doc), reads

    def profiled_call(self, verb, args, reading=True):
        self.stop_host()
        env = dict(self.env, AREST_PROFILE="1", AREST_PROFILE_READ_MS="0", **durable(HOST, self.store))
        p = subprocess.run([*HOSTS[HOST], self.store, "--call", verb, json.dumps(args)],
                           cwd=self.root, env=env, capture_output=True, encoding="utf-8", timeout=120 * PATIENCE)
        self.assertEqual(p.returncode, 0, p.stderr[-1800:])
        reads = [line for line in p.stderr.splitlines() if line.startswith("read ")]
        # only the Java host says what it read
        self.assertEqual(bool(reads), reading and HOST == "java")
        return json.loads(p.stdout), reads

    def test_crudl(self):
        self.assertFalse(self.menu("ConstraintSpan"))
        self.assertFalse(self.menu("UserIsAuthorizedForPermissionOnFunction"))
        self.assertNotIn("commands", dict(self.call("resource", ["Unknown"])))
        self.assertEqual([f[0] for f in self.menu("Turnstile")["create"]["fields"]],
                         ["id", "TurnstileIsPowered"])
        text, rank = "PieceHasPieceText", "PieceHasPieceRank"
        path = ["Piece", "row-9"]
        self.assertEqual(self.call("assert", [[text, "row-1", "other"]])[0], "committed")
        create = self.menu("Piece")["create"]
        self.assertEqual([f[1] for f in create["fields"]],
                         ["Piece", "Piece has Piece Rank", "Piece has Piece Text"])
        data = {"id": path[-1], text: "first", rank: "1"}
        # The server checks the new key without enumerating the collection
        # to rebuild the offer. Returning a collection still lists its rows.
        added, reads = self.profiled_submit(create["submit"], [[k, data[k]] for k, *_ in create["fields"]])
        self.assertEqual(added["path"], path)
        if reads:
            self.assertTrue(any('SELECT 1 FROM "Piece" WHERE' in s for s in reads))
        self.assertFalse(any('SELECT "Piece" FROM "Piece" ORDER BY' in s for s in reads))
        duplicate = self.submit_form(create, data)
        self.assertEqual(duplicate["status"], "409")
        self.assertEqual([caption for caption, _ in duplicate["links"]], ["row-1", "row-9"])
        actions = self.menu(*path)
        update, delete = actions["update"], actions["delete"]
        self.assertTrue(delete["confirmation"])
        self.assertEqual({k: v for k, _, v, _ in update["fields"]}, {text: "first", rank: "1"})
        for bad in ([[text, "a"], [text, "b"]], [["DispatchIsReleased", "T"]]):
            self.assertEqual(dict(self.call(*update["submit"], bad))["status"], "422")
        second = self.submit_form(update, {text: "second", rank: ""})
        self.assertEqual(second["facts"], [[text, [[path[-1], "second"]]]])
        self.assertEqual(self.submit_form(update)["status"], "409")
        self.assertEqual(self.submit_form(delete)["status"], "409")
        removed = self.submit_form(self.menu(*path)["delete"])
        self.assertEqual(removed["path"], ["Piece"])
        self.assertEqual(removed["links"], [["row-1", ["Piece", "row-1"]]])
        self.assertEqual(dict(self.call("resource", path))["status"], "404")
        self.assertEqual(self.server.calls, [])

    def test_crudl_unary(self):
        create = self.menu("Turnstile")["create"]
        descriptor = dict(dict(create["design"])["TurnstileIsPowered"])
        self.assertEqual(descriptor["Control"], "switch")
        self.assertEqual(descriptor["Items"], ["T"])
        self.assertEqual([k for k, _ in create["design"]], [f[0] for f in create["fields"]])
        data = {"id": "turn-12", "TurnstileIsPowered": "yes"}
        self.assertEqual(self.submit_form(create, data)["status"], "422")
        data["TurnstileIsPowered"] = "T"
        item = self.submit_form(create, data)
        self.assertEqual(item["path"], ["Turnstile", "turn-12"])
        self.assertIn("TurnstileIsActive", dict(item["facts"]))
        notes = [(item["facts"][int(i)-1][0], rule) for i, rule in item["explanations"]]
        self.assertTrue(any(k == "TurnstileIsActive" and "is powered" in rule for k, rule in notes), notes)
        edit = self.menu(*item["path"])["update"]
        self.assertEqual(edit["fields"][0][2], "T")
        self.assertEqual([f[0] for f in edit["fields"]], ["TurnstileIsPowered"])
        off = self.submit_form(edit, {"TurnstileIsPowered": ""})
        self.assertEqual(off["kind"], "item")
        self.assertNotIn("TurnstileIsActive", dict(off["facts"]))
        self.assertNotIn("TurnstileIsPowered", dict(off["facts"]))

    def test_crudl_relation(self):
        add = self.menu("Campus")["create"]
        self.assertEqual(self.submit_form(add, {"id": "first"})["path"], ["Campus", "first"])
        rel = "ParcelVisitsCampus"
        create = self.menu(rel)["create"]
        self.assertEqual(self.submit_form(create, {"1": "box"})["status"], "422")
        first = self.submit_form(create, {"1": "box", "2": "first"})
        self.assertEqual(first["path"], [rel, "box", "first"])
        self.assertIn(["Campus", "first"], [path for _, path in first["references"]])
        self.assertNotIn("delete", self.menu("Campus", "first"))
        second = self.submit_form(self.menu(*first["path"])["update"], {"2": "second"})
        self.assertEqual(second["path"], [rel, "box", "second"])
        self.assertEqual(dict(self.call("resource", first["path"]))["status"], "404")
        self.assertEqual(self.submit_form(self.menu(*second["path"])["delete"])["path"], [rel])
        self.assertEqual(self.submit_form(self.menu("Campus", "first")["delete"])["path"], ["Campus"])
        self.assertEqual(dict(self.call("resource", ["Campus", "first"]))["status"], "404")

    def test_a_time_left_empty_is_the_present(self):
        link = "DepotWasInspectedAtTimestamp"
        self.assertEqual(self.call("assert", [["DepotServesCampus", "d0", "c0"]])[0], "committed")
        form = self.menu(link, "d0")["create"]
        depot, when = form["fields"]
        self.assertEqual((depot[2:], when[2:]), (["d0", "T"], ["", "F"]))
        design = dict(dict(form["design"])["2"])
        self.assertEqual((design["JSONFormat"], design["Placeholder"]), ("date-time", "now"))
        before = datetime.datetime.now(datetime.timezone.utc)
        done = self.submit_form(form)
        self.assertEqual(done["outcome"], "committed", done)
        (key, moment), = self.facts("d0")[link]
        self.assertLess(abs((datetime.datetime.fromisoformat(moment) - before).total_seconds()), 60)
        # A time that is given is kept, and what is required still has to be.
        self.assertEqual(self.submit_form(self.menu(link, "d0")["create"], {"2": "2026-01-02T03:04:05Z"})["outcome"], "committed")
        self.assertIn(["d0", "2026-01-02T03:04:05Z"], self.facts("d0")[link])
        self.assertEqual(self.submit_form(self.menu(link)["create"])["status"], "422")

    def test_a_step_at_a_time_is_taken_now(self):
        link = "BargePilotMoorsBargeAtTimestamp"
        for name in ("b1", "b2", "b3"):
            self.assertEqual(self.call("create", [["Barge", name]])[0], "committed")
        for name, given, exact in [("b1", [["1", "kim"]], None), ("b2", [["1", "kim"], ["3", "now"]], None),
                                   ("b3", [["3", "2026-01-02T03:04:05Z"], ["1", "kim"]], "2026-01-02T03:04:05Z")]:
            step = dict(self.call("actions", name)[0])
            self.assertEqual(step["fields"], [["1", "Barge Pilot"], ["3", "Timestamp", "now"]])
            # what is no field of the step is refused, and so is a step without a value that nothing else gives
            for wrong in ([["1", "kim"], ["9", "x"]], [["3", ""]], [["1", ""], ["3", "now"]]):
                self.assertEqual(dict(self.call(*step["submit"], wrong))["status"], "422", wrong)
            before = datetime.datetime.now(datetime.timezone.utc)
            done = dict(self.call(*step["submit"], given))
            self.assertEqual((done["status"], done["state"]), ("200", "moored"), done)
            (pilot, barge, moment), = self.facts(name)[link]
            self.assertEqual((pilot, barge), ("kim", name))
            if exact:
                self.assertEqual(moment, exact)
            else:
                self.assertLess(abs((datetime.datetime.fromisoformat(moment) - before).total_seconds()), 60)

    def test_isolated_relation_scope(self):
        link, paired = "DepotServesCampus", "DepotPairsWithCampus"
        rows = [[link, f"d{i}", f"c{i}"] for i in range(32)]
        # A bound identifier may itself contain JSON punctuation.
        destination = 'd"2,[]'
        rows[2][1] = destination
        self.assertEqual(self.call("assert", rows + [[paired, "d0", "c0"]])[0], "committed")

        def edit(command, depot, campus, expected):
            doc, reads = self.profiled_submit(command["submit"], [["1", depot], ["2", campus]])
            self.assertEqual(doc["outcome"], "committed", doc)
            self.assertEqual(doc["path"], [link, depot, campus])
            probes = [s for s in reads if f'FROM "{link}"' in s]
            # the links of the depots the edit reaches, asked for by one depot or by several at once: what stands is
            # read, then what the change follows, and neither read brings another depot's links
            keyed = ('WHERE "Depot" = ?1', 'WHERE "Depot" IN (SELECT value FROM json_each(?1))')
            sets = [s for s in probes if s.endswith(keyed)]
            if reads:
                self.assertEqual(max((int(s.split()[3]) for s in sets), default=0), expected, probes)
            for line in probes:
                self.assertIn("?1", line)
                self.assertNotIn(destination, line)
                if line not in sets:
                    self.assertLessEqual(int(line.split()[3]), 2, line)
            # Outstanding calls are eligible for retry across entities.
            # Probe their predicates before consulting a connection.
            owed = [s for s in reads if 'FROM "PredicateIsOwedForObjectTypeInstance"' in s]
            if reads:
                self.assertTrue(owed, reads)
            self.assertTrue(all('WHERE "Predicate" = ?1' in s for s in owed), owed)
            self.assertFalse(any('"DomainConnectsToFederationHasSendMode"' in s for s in reads))
            return doc["path"]

        # Editing either endpoint reads the old and new key. Other
        # depots' links do not enter the repair or its verdict.
        # Creation sees d0's one row. The combined update sees its two
        # rows and the destination's one row.
        path = edit(self.menu(link)["create"], "d0", "c1", 1)
        moved = edit(self.menu(*path)["update"], destination, "c3", 3)
        self.assertEqual(dict(self.call("resource", path))["status"], "404")
        self.assertEqual(dict(self.call("resource", moved))["status"], "200")
        self.assertEqual(dict(self.call("resource", [link, "d31", "c31"]))["status"], "200")

        # The other relation has disjoint unique spans. Either role
        # alone would miss one of these two conflicts.
        for depot, campus in [("d1", "c0"), ("d0", "c1")]:
            with self.subTest(depot=depot, campus=campus):
                refused = self.call("assert", [[paired, depot, campus]])
                self.assertEqual(refused[0], "refused", refused)
                self.assertIn("at most one", str(refused[1]))
        self.assertEqual(self.call("verify"), "T")

    def test_crudl_permissions(self):
        self.env = dict(self.env, AREST_LOGIN="Ada")
        path, text, rank = ["Piece", "s1"], "PieceHasPieceText", "PieceHasPieceRank"
        grant = "UserIsAuthorizedForPermissionOnFunction"
        self.assertEqual(self.call("assert", [[text, "s1", "hidden"], [rank, "s1", "5"]])[0], "committed")
        old = self.menu(*path)
        add = self.menu("Campus")["create"]
        grants = [[grant, "Ada", op, "Piece"] for op in ["list", "create", "update", "delete"]]
        self.assertEqual(self.call("assert", [["UserIsAuthenticated", "Ada"], *grants,
            [grant, "Ada", "read", "Campus"], [grant, "Ada", "create", "Campus"], [grant, "Bo", "list", "Campus"],
            [grant, "Bo", "read", text], [grant, "Bo", "list", "Piece"]])[0], "committed")
        # A create offer still needs list access, even though revalidation
        # skips the identifier query and both read and create are granted.
        self.assertEqual(self.submit_form(add, {"id": "not-listed"})["status"], "409")
        self.assertEqual(dict(self.call("resource", ["Campus", "not-listed"]))["status"], "404")
        self.assertEqual(dict(self.call("resource", ["Piece"]))["links"], [["s1", []]])
        self.assertEqual(dict(self.call("resource", path))["status"], "403")
        self.assertEqual(self.submit_form(old["delete"])["status"], "409")
        self.assertEqual(self.call("assert", [[grant, "Ada", "read", "Piece"]])[0], "committed")
        item = dict(self.call("resource", path))
        self.assertNotIn("hidden", str(item))
        self.assertEqual(self.submit_form(old["update"])["status"], "409")
        menu = self.menu(*path)
        self.assertEqual(list(menu), ["update"])
        self.assertEqual(self.submit_form(menu["update"], {rank: "6"})["outcome"], "committed")
        self.assertEqual(self.facts("s1")[text], [["s1", "hidden"]])
        self.assertEqual(self.call("assert", [[grant, "Bo", "update", rank]])[0], "committed")
        self.assertFalse(self.menu(*path))
        self.assertEqual(self.submit_form(menu["update"])["status"], "409")
        # A column granted to an Access Role is closed to everybody else, also where nobody holds the role.
        self.assertIn("Piece Rank", str(self.call("resource", path)))
        self.assertEqual(self.call("assert", [["AccessRoleIsAuthorizedForPermissionOnFunction", "keeper", "read", rank]])[0],
                         "committed")
        self.assertNotIn("Piece Rank", str(self.call("resource", path)))

    def test_machine_reference(self):
        key = "docket-new"
        self.assertEqual(self.call("create", [["Docket", key]])[0], "committed")
        self.assert_docket(key, "unopened", take=["open docket"], reach=["opened", "filed"])
        self.stop_host()
        self.assert_docket(key, "unopened", take=["open docket"], reach=["opened", "filed"])
        self.assertEqual(self.call("verify"), "T")

    def test_machine_incremental(self):
        key, other = "docket-one", "docket-two"
        for name in (key, other):
            self.assertEqual(self.call("create", [["Docket", name]])[0], "committed")

        def check(status, **expected):
            self.assert_docket(key, status, **expected)
            self.assert_docket(other, "unopened", take=["open docket"], reach=["opened", "filed"])

        # A trigger that finds no transition moves nothing, then or later.
        self.assertEqual(self.call("assert", [["DocketIsFiled", key]])[0], "committed")
        check("unopened", take=["open docket"], reach=["opened", "filed"])
        # The first role only spells another docket's id. The subject is role two.
        self.assertEqual(self.call("assert", [["DeskCodeOpensDocket", other, key]])[0], "committed")
        check("opened", take=["file docket"], reach=["filed"], passed=["open docket"])
        # Stated again, it is an event again.
        self.assertEqual(self.call("assert", [["DocketIsFiled", key]])[0], "committed")
        check("filed", passed=["open docket", "file docket"], owed=["record filing"])
        self.assertEqual(self.call("retract", [["Docket", key], ["DocketIsFiled", "T"]])[0], "committed")
        check("opened", take=["file docket"], reach=["filed"], passed=["open docket"])
        # Compare with the full closure once after all the incremental writes.
        self.assertEqual(self.call("verify"), "T")
        self.assertEqual(self.server.calls, [])

    def test_move_trigger_endpoint(self):
        # A replacement at role one takes the role-two trigger from one resource
        # to another. An indirect denial and a second support both matter.
        a, b = "old-docket", "new-docket"
        trigger = "DeskCodeOpensDocket"
        self.assertEqual(self.call("assert", [
            ["DocketIsFiled", a], ["DocketIsFiled", b], [trigger, "desk", a]
        ])[0], "committed")
        self.assertNotIn("DocketIsPending", self.facts(a))
        self.assertEqual(self.facts(b)["DocketIsPending"], [[b]])
        self.assertEqual(self.call("replace", [["DeskCode", "desk"], [trigger, b]])[0], "committed")
        # Only the trigger of the last step takes a step back, and a was filed since.
        self.assert_docket(a, "filed", passed=["open docket", "file docket"], owed=["record filing"])
        self.assert_docket(b, "opened", take=["file docket"], reach=["filed"], passed=["open docket"])
        self.assertEqual(self.facts(a)["DocketIsPending"], [[a]])
        self.assertNotIn("DocketIsPending", self.facts(b))
        self.assertEqual(self.call("assert", [[trigger, "second", b]])[0], "committed")
        self.assertEqual(self.call("retract", [["DeskCode", "desk"], [trigger, b]])[0], "committed")
        # A second fact still names b in the trigger's role.
        self.assertEqual(self.facts(b)["DocketIsOpened"], [[b]])
        self.assertNotIn("DocketIsPending", self.facts(b))
        self.assert_docket(b, "opened", take=["file docket"], reach=["filed"], passed=["open docket"])
        self.assertEqual(self.call("retract", [["DeskCode", "second"], [trigger, b]])[0], "committed")
        self.assert_docket(b, "unopened", take=["open docket"], reach=["opened", "filed"])
        self.assertEqual(self.server.calls, [])

    def test_csdp_guards(self):
        pending, ready = "design-pending", "design-evaluated"
        trigger = "SchemaDesignAddsValueAndSubtypeConstraints"
        steps = ["SchemaDesignNotesElementaryFacts", "SchemaDesignPopulatesFactTypes",
                 "SchemaDesignTrimsSchemaAndNotesDerivations", "SchemaDesignAddsUniquenessConstraints",
                 "SchemaDesignAddsMandatoryRoles"]
        rows = [["SchemaDesignIsEvaluated", ready]]
        for key in (pending, ready):
            rows.extend([["SchemaDesignTargetsDomain", key, "trial"],
                         ["SchemaDesignProposesFunction", key, "DispatchIsReleased"]])
            rows.extend([ft, key] for ft in steps)
        self.assertEqual(self.call("assert", rows)[0], "committed")

        def at_six(key):
            facts = self.facts(key)
            self.assertEqual(facts["ObjectTypeInstanceIsCurrentlyInStatus"], [[key, "step6-value-subtype"]])
            self.assertIn([key, "prove-design"], facts["ObjectTypeInstanceMayTakeTransition"])
            self.assertNotIn([key, "prove-design"], facts.get("ObjectTypeInstanceHasPassedTransition", []))
            return facts

        # Both subjects have the same forecast. Only one has the derived witness.
        self.assertNotIn("SchemaDesignTakesNothingAway", at_six(pending))
        self.assertEqual(at_six(ready)["SchemaDesignTakesNothingAway"], [[ready]])
        self.assertNotIn("prove-design", [dict(a)["transition"] for a in self.call("actions", pending)])
        offers = {dict(a)["transition"]: dict(a) for a in self.call("actions", ready)}
        link = offers["prove-design"]["submit"]
        self.assertEqual(self.call("assert", [[trigger, pending]])[0], "committed")
        self.assertIn([pending], at_six(pending)[trigger])
        accepted = dict(self.call(*link, []))
        self.assertEqual((accepted["status"], accepted["state"]), ("200", "step7-final-checks"))
        self.assertIn([ready, "prove-design"], self.facts(ready)["ObjectTypeInstanceHasPassedTransition"])
        at_six(pending)
        self.stop_host()
        self.assertEqual(self.call("verify"), "T")

    def test_event_guards(self):
        key, a, b = "entry-test", "badge-a", "badge-b"

        def check(subject, moved):
            facts = self.facts(subject)
            status = "unlatched" if moved else "latched"
            passed = [[subject, "admit badge"]] if moved else []
            self.assertEqual(facts["ObjectTypeInstanceIsCurrentlyInStatus"], [[subject, status]])
            self.assertEqual(facts.get("ObjectTypeInstanceHasPassedTransition", []), passed)

        # What the readings say and later writes use the same derived predicates.
        check("seed-open", True)
        check("seed-shut", False)
        # The subject is role two. Neither posted event has both badge witnesses.
        self.assertEqual(self.call("assert", [
            ["TurnstileIsPowered", key], ["BadgeIsIssued", a], ["BadgeIsEndorsed", b],
            ["BadgeOpensTurnstile", a, key], ["BadgeOpensTurnstile", b, key],
            # Both derived witnesses for this event arise in this write.
            ["BadgeOpensTurnstile", "batch-badge", "batch-gate"],
            ["TurnstileIsPowered", "batch-gate"], ["BadgeIsIssued", "batch-badge"],
            ["BadgeIsEndorsed", "batch-badge"],
        ])[0], "committed")
        self.assertEqual(self.facts(a)["BadgeIsValid"], [[a]])
        check(key, False)
        check("batch-gate", True)
        # A guard is asked when the event is stated. Its witnesses move nothing.
        self.assertEqual(self.call("assert", [["BadgeIsEndorsed", a]])[0], "committed")
        check(key, False)
        self.assertEqual(self.call("assert", [["BadgeOpensTurnstile", b, key]])[0], "committed")
        check(key, False)
        self.assertEqual(self.call("assert", [["BadgeOpensTurnstile", a, key]])[0], "committed")
        check(key, True)
        self.assertEqual(self.call("retract", [["Badge", a], ["BadgeIsIssued", "T"]])[0], "committed")
        self.assertNotIn("BadgeIsValid", self.facts(a))
        check(key, True)
        self.assertEqual(self.call("retract", [["Turnstile", key], ["TurnstileIsPowered", "T"]])[0], "committed")
        check(key, True)
        check("seed-open", True)
        check("batch-gate", True)
        self.stop_host()
        self.assertEqual(self.call("verify"), "T")

    def test_guarded_write_scope(self):
        # The same id is a badge on one gate and identifies a different gate.
        # An existing badge membership cannot stand in for the gate filing.
        key, other = "seed-issued", "seed-open"
        membership = "ObjectTypeInstanceIsInstanceOfObjectType"
        current = "ObjectTypeInstanceIsCurrentlyInStatus"
        transition = "stop turnstile"
        before = self.facts(key)[membership]
        self.assertIn([key, "Badge"], before)
        self.assertNotIn([key, "Turnstile"], before)
        change, reads = self.profiled_call("assert", [[
            ["TurnstileIsPowered", key],
            ["GuardGuardsTransition", "stop needs power", transition],
            ["GuardReferencesFactType", "stop needs power", "TurnstileIsActive"],
        ]])
        self.assertEqual(change[0], "committed")
        # This declaration edit reaches thousands of reverse witnesses.
        # It must never issue a statement per (role, identifier) pair.
        if reads:
            self.assertTrue(any(" IN (SELECT value FROM json_each(?1))" in s for s in reads))
        self.assertLessEqual(len(reads), 1024)
        facts = self.facts(key)
        self.assertIn([key, "Turnstile"], facts[membership])
        self.assertEqual(facts[current], [[key, "latched"]])
        item = dict(self.call("resource", ["Turnstile", key]))
        link = next(dict(a)["submit"] for a in item["actions"] if dict(a)["transition"] == transition)

        answer, reads = self.profiled_submit(link, [])
        self.assertEqual((answer["status"], answer["state"]), ("200", "halted"))
        rows = [int(line.split()[3]) for line in reads]
        # These fixture budgets allow the machine declarations, guard probes
        # and effects, but exclude both per-role fanout and a bulk schema read.
        self.assertLessEqual(len(rows), 192)
        self.assertLessEqual(sum(rows), 512)
        # The gate stands in a stored Status, so its other events are not read.
        # Only whether there is one is asked, since an event names a gate.
        self.assertFalse([s for s in reads if '"BadgeOpensTurnstile"' in s and "SELECT 1 WHERE EXISTS" not in s])
        # Neither the Dispatch nor Docket machine governs this subject.
        for trigger in ("DispatchIsReleased", "DispatchIsArchived", "DeskCodeOpensDocket", "DocketIsFiled"):
            self.assertFalse(any(f'"{trigger}"' in s for s in reads), trigger)

        # Retracting the badge witness moves no gate.
        self.assertEqual(self.facts(other)[current], [[other, "unlatched"]])
        self.assertEqual(self.call("retract", [["Badge", key], ["BadgeIsIssued", "T"]])[0], "committed")
        self.assertEqual(self.facts(other)[current], [[other, "unlatched"]])
        self.assertEqual(self.facts(key)[current], [[key, "halted"]])
        self.assertEqual(self.call("verify"), "T")
        self.assertEqual(self.server.calls, [])

    def test_dynamic_guard(self):
        key, guard, transition = "entry-dynamic", "stop needs power", "stop turnstile"
        self.assertEqual(self.call("create", [["Turnstile", key]])[0], "committed")

        def offers():
            return {dict(a)["transition"]: dict(a)["submit"] for a in self.call("actions", key)}

        link = offers()[transition]
        binding = ["GuardGuardsTransition", transition]
        reference = ["GuardReferencesFactType", "TurnstileIsActive"]
        self.assertEqual(self.call("assert", [[k, guard, v] for k, v in (binding, reference)])[0], "committed")
        self.assertNotIn(transition, offers())
        self.assertEqual(dict(self.call(*link, []))["status"], "409")
        self.assertEqual(self.call("assert", [["TurnstileIsPowered", key]])[0], "committed")
        self.assertEqual(offers()[transition], link)
        self.assertEqual(self.call("retract", [["Turnstile", key], ["TurnstileIsPowered", "T"]])[0], "committed")
        self.assertNotIn(transition, offers())
        self.assertEqual(self.call("retract", [["Guard", guard], binding, reference])[0], "committed")
        self.assertEqual(offers()[transition], link)
        self.assertEqual(dict(self.call(*link, []))["state"], "halted")
        # A guard declared later asks nothing of the steps taken before.
        self.assertEqual(self.call("assert", [[k, guard, v] for k, v in (binding, reference)])[0], "committed")
        current = "ObjectTypeInstanceIsCurrentlyInStatus"
        self.assertEqual(self.facts(key)[current], [[key, "halted"]])
        # A guard without a reference blocks its transition.
        self.assertEqual(self.call("retract", [["Guard", guard], reference])[0], "committed")
        other = "entry-self"
        self.assertEqual(self.call("assert", [["TurnstileIsStopped", other]])[0], "committed")
        self.assertEqual(self.facts(other)[current], [[other, "latched"]])
        # A reference to the positive event requires no separate witness row.
        self.assertEqual(self.call("assert", [[reference[0], guard, "TurnstileIsStopped"]])[0], "committed")
        self.assertEqual(self.call("assert", [["TurnstileIsStopped", other]])[0], "committed")
        self.assertEqual(self.facts(other)[current], [[other, "halted"]])
        self.assertEqual(self.server.calls, [])

    def test_submit(self):
        self.assertIn("submit", {t["name"] for t in self.rpc("tools/list", {})["tools"]})
        self.assertEqual(self.call("assert", [
            ["DispatchConcernsParcel", "d1", "box"], ["ClerkCodeIdentifiesDispatch", "used", "d2"]
        ])[0], "committed")
        item = dict(self.call("resource", ["Dispatch", "d1"]))
        self.assertEqual(item["state"], "packed")
        check = next(dict(a) for a in item["actions"] if dict(a)["transition"] == "check parcel")
        link = check["submit"]
        refused = dict(self.call(*link, [["1", "used"]]))
        self.assertEqual((refused["status"], refused["outcome"]), ("422", "refused"))
        self.assertIn("Each Clerk Code identifies at most one Dispatch.", str(refused["details"]))
        self.assertNotIn("d2", str(refused["details"]))
        self.assertEqual(dict(self.call("resource", item["path"])), item)
        accepted = dict(self.call(*link, [["1", "fresh"]]))
        self.assertEqual(accepted["state"], "checked")
        self.assertEqual(accepted["actions"], [])
        self.assertIn(["fresh", "d1"], self.facts("d1")["ClerkCodeIdentifiesDispatch"])
        self.assertEqual(dict(self.call(*link, [["1", "again"]]))["status"], "409")
        self.assertEqual(self.server.calls, [])

    def test_submit_permissions(self):
        self.env = dict(self.env, AREST_LOGIN="Ada")
        grant = "UserIsAuthorizedForPermissionOnFunction"
        path = ["Dispatch", "d1"]
        self.assertEqual(self.call("assert", [["DispatchConcernsParcel", "d1", "box"]])[0], "committed")
        offer = dict(self.call("resource", path))
        link = next(dict(a)["submit"] for a in offer["actions"] if dict(a)["transition"] == "release parcel")
        self.assertEqual(self.call("assert", [[grant, "Ada", "read", "Dispatch"],
                                               [grant, "Ada", "create", "Dispatch"]])[0], "committed")
        self.assertEqual(dict(self.call("resource", path))["status"], "403")
        self.assertEqual(dict(self.call("resource", []))["links"], [])
        self.assertEqual(self.call("assert", [
            ["UserIsAuthenticated", "Ada"], [grant, "Bo", "create", "Dispatch is released"],
            [grant, "Bo", "read", "Parcel receives Dispatch"],
            ["GuardGuardsTransition", "check with depot", "archive parcel"]
        ])[0], "committed")
        self.assertEqual(dict(self.call("resource", []))["links"], [["Dispatch", ["Dispatch"]]])
        restricted = dict(self.call("resource", path))
        self.assertNotIn("box", str(restricted))
        self.assertEqual([dict(a)["transition"] for a in restricted["actions"]], ["check parcel"])
        self.assertEqual(dict(self.call(*link, []))["status"], "409")
        self.assertEqual(self.call("assert", [
            ["UserHasAccessRole", "Ada", "operator"],
            ["AccessRoleIsAuthorizedForPermissionOnFunction", "operator", "create", "DispatchIsReleased"]
        ])[0], "committed")
        self.assertEqual(dict(self.call(*link, []))["outcome"], "committed")
        self.assertEqual(self.server.calls, [])

    def test_designated_permission(self):
        """A caller whom the fact type of an app's own holds is asked nothing more."""
        path, trusted = ["Dispatch", "d1"], "UserIsHuman"
        self.assertEqual(self.call("assert", [["DispatchConcernsParcel", "d1", "box"]])[0], "committed")

        def pages(name):
            self.stop_host()
            self.env = dict(self.env, AREST_LOGIN=name)
            return [dict(self.call("resource", p)) for p in ([], path)]

        free = pages("Ada")
        self.assertEqual(self.call("assert", [[trusted, "Ada"], ["UserIsAuthenticated", "Bo"],
            ["UserIsAuthorizedForPermissionOnFunction", "Bo", "read", "Dispatch"]])[0], "committed")
        # No app names the fact type, so that it says nothing of who may.
        self.assertEqual([p["status"] for p in pages("Ada")], ["200", "403"])
        self.assertEqual(self.call("assert", [["AppAnswersAuthorizationWithFactType", "reader", trusted]])[0],
                         "committed")
        self.assertEqual(pages("Ada"), free)
        link = next(dict(a)["submit"] for a in free[1]["actions"] if dict(a)["transition"] == "release parcel")
        for name in ("Bo", ""):
            root, item = pages(name)
            self.assertEqual(root["links"], [["Dispatch", ["Dispatch"]]] if name else [])
            self.assertEqual((item["status"], item["actions"]), ("200" if name else "403", []))
            self.assertEqual(dict(self.call(*link, []))["status"], "409")
        pages("Ada")
        self.assertEqual(dict(self.call(*link, []))["outcome"], "committed")
        self.assertEqual(self.call("retract", [["User", "Ada"], [trusted, "T"]])[0], "committed")
        self.assertEqual(pages("Ada")[1]["status"], "403")
        self.assertEqual(self.server.calls, [])

    def test_navigation_indexes(self):
        # These include a grouped reverse role, an operation shared by
        # multiple users, and a path whose primary key starts at role two.
        uri = (self.store / "store.db").as_uri() + "?mode=ro"
        probes = [
            ('SELECT * FROM "ObjectTypeInstanceMayTakeTransition" WHERE "ObjectTypeInstance"=?1', ("d1",)),
            ('SELECT 1 FROM "ObjectTypeInstance" WHERE "GuardGuardsTransition"=?1 '
             'AND "GuardGuardsTransition" IS NOT NULL', ("archive parcel",)),
            ('SELECT * FROM "BadgeOpensTurnstile" WHERE "Turnstile"=?1', ("seed-open",)),
            ('SELECT * FROM "GuardReferencesFactType" WHERE "FactType"=?1', ("BadgeIsValid",)),
            ('SELECT 1 FROM "UserIsAuthorizedForPermissionOnFunction" '
             'WHERE "Function"=?1 AND "Permission"=?2', ("Dispatch", "read")),
            ('SELECT DISTINCT "Position" FROM "RoleHasPositionInReading" '
             'WHERE "Role"=?1 ORDER BY "Position"', ("FactTypeHasRole.2",)),
        ]
        with closing(sqlite3.connect(uri, uri=True)) as db:
            db.execute("PRAGMA automatic_index=OFF")
            stem = """rtrim("Turnstile",'0123456789')"""
            digits = f"""ltrim(substr("Turnstile",length({stem})+1),'0')"""
            items = (f'SELECT "Turnstile" FROM "Turnstile" ORDER BY {stem},'
                     f'length({digits}),{digits},"Turnstile"')
            plan = [row[3] for row in db.execute("EXPLAIN QUERY PLAN " + items)]
            self.assertTrue(any("arest.nav.items.Turnstile" in step for step in plan), plan)
            self.assertFalse(any("TEMP B-TREE" in step for step in plan), plan)
            for query, args in probes:
                with self.subTest(query=query):
                    plan = [row[3] for row in db.execute("EXPLAIN QUERY PLAN " + query, args)]
                    self.assertTrue(any("SEARCH " in step for step in plan), plan)
                    self.assertFalse(any("TEMP B-TREE" in step for step in plan), plan)

    def guard_navigation_reads(self, parcel, *, grants=False):
        # A global projection followed by an in-memory filter can return
        # the right item while still reading every unrelated value. In
        # this disposable copy only, fail if SQLite evaluates such a value.
        self.stop_host()
        traps = [
            ("ObjectTypeInstanceMayTakeTransition", "ObjectTypeInstance", parcel, "Transition"),
            ("ObjectTypeInstance", "ObjectTypeInstance", parcel, "ObjectTypeInstanceIsCurrentlyInStatus"),
        ]
        if grants:
            traps.append(("UserIsAuthorizedForPermissionOnFunction", "User", "Outside", "Permission"))
        with closing(sqlite3.connect(self.store / "store.db")) as db, db:
            for table, key, value, field in traps:
                cols = [row[1] for row in db.execute(f'PRAGMA table_info("{table}")')]
                projection = ['"' + col.replace('"', '""') + '"' for col in cols]
                literal, = db.execute("SELECT quote(?)", (value,)).fetchone()
                projection[cols.index(field)] = (
                    f'CASE WHEN "{key}" = {literal} THEN abs(-9223372036854775808) '
                    f'ELSE "{field}" END AS "{field}"'
                )
                db.execute(f'ALTER TABLE "{table}" RENAME TO "source_{table}"')
                db.execute(f'CREATE VIEW "{table}" AS SELECT {", ".join(projection)} FROM "source_{table}"')
                with self.assertRaisesRegex(sqlite3.OperationalError, "integer overflow"):
                    db.execute(f'SELECT "{field}" FROM "{table}"').fetchall()

    def test_navigation_scope(self):
        grant = "UserIsAuthorizedForPermissionOnFunction"
        field = "DispatchConcernsParcel"
        path = ["Dispatch", "ready"]
        rows = [
            [field, "ready", "hidden-parcel"], [field, "done", "other-parcel"],
            ["ClerkCodeIdentifiesDispatch", "checked-by", "done"],
            ["GuardGuardsTransition", "confirm archive", "archive parcel"],
            ["UserIsAuthenticated", "Ada"], ["UserIsAuthenticated", "Bo"],
            [grant, "Ada", "read", "Dispatch"], [grant, "Ada", "create", "Dispatch"],
            [grant, "Bo", "read", "Dispatch"], [grant, "Bo", "create", "Dispatch is released"],
            [grant, "Bo", "read", "Parcel receives Dispatch"],
            [grant, "Outside", "read", "ParcelHasParcelCode"],
            [grant, "SignedOut", "read", "Dispatch"], [grant, "SignedOut", "create", "Dispatch"],
        ]
        self.assertEqual(self.call("assert", rows)[0], "committed")
        self.guard_navigation_reads("hidden-parcel", grants=True)

        def as_user(name):
            self.stop_host()
            self.env = dict(self.env, AREST_LOGIN=name)
            item = dict(self.call("resource", path))
            self.assertEqual(self.call("actions", "ready"), item["actions"])
            return item

        # Bo's explicit trigger and field grants prevent Ada's broader
        # collection permissions from inheriting those specific rights.
        ada = as_user("Ada")
        self.assertEqual((ada["status"], ada["state"]), ("200", "packed"))
        self.assertNotIn("hidden-parcel", str(ada))
        self.assertEqual([dict(a)["submit"] for a in ada["actions"]], [["submit", *path, "check parcel"]])
        done = dict(self.call("resource", ["Dispatch", "done"]))
        self.assertEqual((done["state"], done["actions"]), ("checked", []))
        self.assertEqual(self.call("actions", "done"), [])

        bo = as_user("Bo")
        self.assertEqual((bo["status"], bo["state"]), ("200", "packed"))
        self.assertEqual(dict(bo["facts"])[field], [["ready", "hidden-parcel"]])
        self.assertEqual([dict(a)["submit"] for a in bo["actions"]], [["submit", *path, "release parcel"]])

        denied = as_user("SignedOut")
        self.assertEqual((denied["status"], denied["actions"], denied["facts"]), ("403", [], []))
        self.assertNotIn("state", denied)
        self.assertEqual(self.server.calls, [])

    def test_read_server(self):
        ft = "DispatchConcernsParcel"
        self.assertEqual(self.call("assert", [[ft, "d1", "p1"]])[0], "committed")
        self.assertEqual(self.facts("d1")["ObjectTypeInstanceIsCurrentlyInStatus"], [["d1", "packed"]])
        before = self.call("actions", "d1")
        resource = self.call("resource", ["Dispatch", "d1"])
        self.assertIn("release parcel", [dict(a)["transition"] for a in before])
        tables, nav = self.call("rmap"), self.call("nav")
        cells = self.call("declarations")
        self.assertIn(["power check", "admit badge"], dict(cells)["GuardGuardsTransition"])
        self.assertIn(["power check", "TurnstileIsActive"], dict(cells)["GuardReferencesFactType"])
        self.assertIn(["reader", "split-view"], dict(cells)["AppHasFormFactor"])
        def entry_actions():
            return [dict(a)["transition"] for a in self.call("actions", "seed-shut")]
        self.assertEqual(entry_actions(), ["stop turnstile"])
        self.stop_host()
        # No compiler inputs beside the projected facts, and no host input files
        # from the compiled package beside a closed database.
        new = self.root / "reopened"
        new.mkdir()
        shutil.copyfile(self.store / "store.db", new / "store.db")
        self.store = new
        exe = CENSUS.with_suffix(".exe") if os.name == "nt" else CENSUS
        env = {k: v for k, v in self.env.items() if not k.startswith(("AREST_", "CENSUS_"))}
        p = subprocess.run([exe, "--from-facts", "--read-server"], cwd=new, env=env,
                           input=json.dumps([[k, vs[::-1]] for k, vs in cells[::-1]]),
                           encoding="utf-8", capture_output=True, timeout=90)
        self.assertEqual(p.returncode, 0, p.stderr)
        self.assertNotIn('DEF("verb:assert"', p.stdout)
        self.assertNotIn('DEF("app:init"', p.stdout)
        (new / "app.lam").write_text(p.stdout, encoding="utf-8")
        tools = {t["name"] for t in self.rpc("tools/list", {})["tools"]}
        self.assertEqual(tools, {"query", "get", "rmap", "nav", "actions", "describe", "declarations",
                                 "say", "consequences", "validate", "resource", "navigate", "panes"})
        # The read-only server keeps the guard decision but emits no submit address.
        self.assertEqual(entry_actions(), ["stop turnstile"])
        self.assertIn(["seed-shut", "admit badge"],
                      self.facts("seed-shut")["ObjectTypeInstanceMayTakeTransition"])
        forecast = [a[:4] for a in before]
        without_writes = [[k, forecast if k == "actions" else v] for k, v in resource if k != "commands"]
        self.assertEqual(self.call("resource", ["Dispatch", "d1"]), without_writes)
        replay = self.call("navigate", [], ["Dispatch", "d1"], [["master", "480"]], [], [], [])
        self.assertEqual(replay[1], [["FormFactor", "split-view"]])
        self.assertEqual(self.call("validate"), [])
        sample = [["ParcelIsSorted", "box"]]
        [[c, action, missing]] = self.call("consequences", "ParcelIsRouted", sample)
        self.assertEqual((action, missing), ("fill", [["ParcelIsRouted", "box"]]))
        self.assertEqual(self.call("consequences", "ParcelIsRouted", sample + [["ParcelIsExempt", "box"]]),
                         [[c, "fill", []]])
        [[_, action, missing]] = self.call("consequences", "ParcelIsSealed", [["ParcelIsScanned", "box"]])
        self.assertEqual((action, missing), ("check", [["ParcelIsSealed", "box"]]))
        # The real metamodel rule has a local join variable and two literal filters.
        role = "opaque-role"
        sample = [["ConstraintSpan", "key", role], ["ConstraintIsSimple", "key"],
                  ["ConstraintIsOfConstraintType", "key", "UC"],
                  ["ConstraintHasModalityOfModalityType", "key", "Alethic"]]
        [[c, action, missing]] = self.call("consequences", "RoleIsFunctional", sample + sample)
        self.assertEqual((action, missing), ("fill", [["RoleIsFunctional", role]]))
        detail = dict(self.call("describe", "ConstraintIsOfConstraintType"))
        slot = c + ".ConstraintIsOfConstraintType.2"
        self.assertIn([slot, "1"], detail["ConstraintSpanHasSequenceNumber"])
        value_range = dict(detail["ConstraintSpanHasValueRange"])[slot]
        self.assertIn(["get", [value_range]], detail["links"])
        [[_, bound]] = self.facts(value_range)["ValueRangeHasLowerBound"]
        self.assertIn([bound, "UC"], self.facts(bound)["BoundHasLexicalValue"])
        for i, value in ((2, "MC"), (3, "Deontic")):
            bad = [row[:] for row in sample]
            bad[i][-1] = value
            self.assertEqual(self.call("consequences", "RoleIsFunctional", bad), [[c, "fill", []]])
        sample[1][1] = "different-key"
        self.assertEqual(self.call("consequences", "RoleIsFunctional", sample), [[c, "fill", []]])
        # A real two-role antecedent projects its arguments into an ordinary fact.
        head = "StatusIsDefinedInStateMachineDefinition"
        steps = self.call("consequences", head, [["StatusIsInitialInStateMachineDefinition", "s", "m"]])
        self.assertEqual([f for _, _, fs in steps for f in fs], [[head, "s", "m"]])
        self.assertEqual(tables, self.call("rmap"))
        self.assertEqual(nav, self.call("nav"))
        self.assertEqual(forecast, self.call("actions", "d1"))
        self.assertEqual(self.call("actions", "unfiled"), [])
        [[dispatch, parcel]] = self.call("query", ["proj", ft, [1, 2]])
        self.assertEqual([dispatch, parcel], ["d1", "p1"])
        d = dict(self.call("describe", ft))
        for op, args in d["links"]:
            self.assertIn(op, tools)
            self.assertTrue(self.call(op, *args))
        spoken = dict(self.call("say", ft, [dispatch, parcel]))
        self.assertIn(["Parcel", "p1", "receives Dispatch", "d1"], spoken.values())
        self.assertEqual(dict(cells), dict(self.call("declarations")))
        # Full validation above needs every row. A recovered navigation
        # request only needs the dispatch's own state and forecast.
        self.guard_navigation_reads("p1")
        self.assertEqual(self.call("resource", ["Dispatch", "d1"]), without_writes)
        self.assertEqual(self.call("actions", "d1"), forecast)
        self.assertEqual(self.server.calls, [])

    def test_seed(self):
        # Read the same identity via MCP, then reopen the database in a fresh host.
        role = "FactTypeHasRole.2"
        self.assertIn(["FactTypeHasRole", role], self.facts(role)["FactTypeHasRole"])
        speech = self.call("synthesize", role)[0]
        self.assertIn(["Fact Type", "FactTypeHasRole", "has Role", role], speech)
        self.assertIn(["Constraint", "FactTypeHasRole.uc.1", "spans Role", role], speech)
        self.stop_host()
        names = {"FactTypeHasReading", "FactTypeHasRole", "ObjectTypePlaysRole", "ReadingIsPrimary",
                 "RoleHasPositionInReading", "ConstraintSpan", "ConstraintIsOfConstraintType",
                 "ConstraintHasModalityOfModalityType"}
        cells = {}
        for ft in sorted(names):
            n = {"ReadingIsPrimary": 1, "RoleHasPositionInReading": 3}.get(ft, 2)
            cells[ft] = self.call("query", ["proj", ft, list(range(1, n + 1))])
        roles = {r for k, r in cells["FactTypeHasRole"] if k in names}
        readings = {r for k, r in cells["FactTypeHasReading"] if k in names}
        uc = {c for c, kind in cells["ConstraintIsOfConstraintType"] if kind == "UC"}
        internal = {c for c, r in cells["ConstraintSpan"] if r in roles and c in uc}
        scope = {
            "FactTypeHasRole": (0, names), "FactTypeHasReading": (0, names),
            "ObjectTypePlaysRole": (1, roles), "ReadingIsPrimary": (0, readings),
            "RoleHasPositionInReading": (2, readings), "ConstraintSpan": (0, internal),
            "ConstraintIsOfConstraintType": (0, internal), "ConstraintHasModalityOfModalityType": (0, internal),
        }
        rows = [[ft, vs] for ft, (i, allowed) in scope.items() for vs in cells[ft] if vs[i] in allowed]
        self.assertIn(["ConstraintSpan", ["FactTypeHasRole.uc.1", role]], rows)
        self.assertIn(["RoleHasPositionInReading", [role, "2", "FactTypeHasRole.primary"]], rows)
        roles = "RoleHasPositionInReading"
        self.assertIn([roles, [roles + ".3", "3", roles + ".primary"]], rows)
        self.assertIn([roles, [roles + ".3", "1", roles + ".alt.1"]], rows)
        lean = TOOLS / "lean-host"
        checked = subprocess.run(["lean", "--run", "tests/Reconstruct.lean"], cwd=lean,
                                 env={**os.environ, "LEAN_PATH": str(lean / ".lake/build/lib/lean")},
                                 input=json.dumps(rows), text=True, capture_output=True, timeout=90)
        self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
        self.assertIn("reconstructed 98 facts, 8 fact types, 8 keys", checked.stdout)

    def replay_from_facts(self, cells, fail=None):
        # This process receives only relation names and rows, in a directory without a package.
        exe = CENSUS.with_suffix(".exe") if os.name == "nt" else CENSUS
        env = {k: v for k, v in self.env.items() if not k.startswith(("AREST_", "CENSUS_"))}
        p = subprocess.run([exe, "--from-facts"], cwd=self.root, env=env,
                           input=json.dumps(cells), encoding="utf-8", capture_output=True, timeout=90)
        if fail is not None:
            self.assertNotEqual(p.returncode, 0)
            self.assertIn(fail, p.stderr + p.stdout)
            return
        self.assertEqual(p.returncode, 0, p.stderr)
        return json.loads(p.stdout)

    def test_from_facts_subtype_storage(self):
        cells = self.call("declarations")
        self.stop_host()
        relation = "FactTypeHasAssimilationAbsorptionChoice"
        edge = "AirManifestIsASubtypeOfManifest"
        # The metamodel separates its own subtypes. Without its choices an edge absorbs while the table is within its width.
        self.assertIn(["ObjectTypeInstanceIsASubtypeOfFunction", "Separate"], dict(cells)[relation])
        cells = [[k, [] if k == relation else rows] for k, rows in cells]

        def choices(*modes):
            return [[k, rows + [[edge, mode] for mode in modes] if k == relation else rows]
                    for k, rows in cells]

        # By default a subtype's fields land in its supertype's table, and no table is wider than the narrowest database takes.
        default = self.replay_from_facts(cells)
        legacy = [[k, rows] for k, rows in cells if k != relation]
        self.assertEqual(self.replay_from_facts(legacy), default)
        absorbed = self.replay_from_facts(choices("Absorb"))
        self.assertEqual(absorbed["rmap"], default["rmap"])
        self.assertEqual(absorbed["ddl"], default["ddl"])
        before = {k: cols for k, cols, _ in default["rmap"]}
        self.assertLessEqual(max(map(len, before.values())), 100)
        self.assertNotIn("AirManifest", before)
        self.assertIn("AirManifestIsSigned", before["Manifest"])
        self.assertEqual(dict(default["inputs"]["filing"])["AirManifestIsSigned"], [[1, ["Air Manifest", "Manifest"]]])

        # Only this edge separates. The parent keeps its data and
        # every player retains the same memberships and constraints.
        rows = choices("Separate")
        separate = self.replay_from_facts(rows)
        self.assertEqual(separate, self.replay_from_facts([[k, vs[::-1]] for k, vs in rows[::-1]]))
        after = {k: cols for k, cols, _ in separate["rmap"]}
        self.assertIn("AirManifestIsSigned", after["AirManifest"])
        self.assertNotIn("AirManifestIsSigned", after["Manifest"])
        self.assertIn("ManifestHasParcelCode", after["Manifest"])
        self.assertNotIn("ManifestHasParcelCode", after["AirManifest"])
        self.assertIn(["AirManifest", after["AirManifest"], ["AirManifest"]], separate["rmap"])
        for result in (absorbed, separate):
            self.assertEqual(result["inputs"]["filing"], default["inputs"]["filing"])
            self.assertEqual(result["program"], default["program"])
        for modes in (("Separate", "Separate"), ("Separate", "Absorb"), ("Absorb", "Separate")):
            with self.subTest(modes=modes):
                self.replay_from_facts(choices(*modes), "multiple assimilation absorption choices")
        self.replay_from_facts(choices("Partition"), "partitioned storage is not implemented")

    def test_from_facts(self):
        replay = self.replay_from_facts

        tables = self.call("rmap")
        nav = self.call("nav")
        ddl = (self.store / "app.lam.ddl").read_text(encoding="utf-8")
        self.stop_host()
        cells = self.call("declarations")
        self.stop_host()
        rng = random.Random(1907)
        rng.shuffle(cells)
        for _, rows in cells:
            rng.shuffle(rows)
        result = replay(cells)
        self.assertEqual(tables, result["rmap"])
        self.assertEqual(nav, result["nav"])
        self.assertEqual(ddl, "".join(stmt + ";\n" for stmt in result["ddl"]))
        ft = "DispatchConcernsParcel"
        self.assertIn([ft, [0]], result["keys"])
        self.assertIn(["Parcel receives Dispatch", ft], result["readings"])
        self.assertIn(["Dispatch concerns Parcel", ft], result["readings"])
        self.assertIn(["FactTypeHasRole", 1], result["mandatory"])
        # A reading goes by its words, and by the way it is written where a hyphen binds a word to the next.
        names = {(name.replace(" - ", "- "), fact_type) for name, fact_type in result["readings"]}
        self.assertEqual(len(names), len(dict(cells)["FactTypeHasReading"]))
        modes = dict(result["modes"])
        self.assertEqual(modes["ParcelIsWeighed"], "semi-derived")
        self.assertEqual(modes["ParcelIsInspected"], "semi-derived-and-stored")
        self.assertEqual(modes["ParcelIsLabelled"], "derived-and-stored")
        self.assertEqual(modes["ParcelIsRouted"], "fully-derived")
        self.assertNotIn("ParcelIsSealed", modes)
        inputs = result["inputs"]
        places = dict(inputs["places"])
        self.assertEqual(places["ParcelIsWeighed"], 1)
        self.assertEqual(places["ParcelIsInspected"], 1)
        self.assertNotIn("ParcelIsLabelled", places)
        self.assertNotIn("ParcelIsRouted", places)
        filing = dict(inputs["filing"])
        self.assertEqual(filing[ft], [[1, ["Dispatch"]], [2, ["Parcel"]]])
        # The Clerk Code is a dependent value. Only Dispatch gets filed.
        self.assertEqual(filing["ClerkCodeIdentifiesDispatch"], [[2, ["Dispatch"]]])
        self.assertIn("Campus", inputs["independent"])
        # The subject is role two in both triggers. The first is absorbed
        # by Dispatch. The second has a table with its own role columns.
        steps = {s["transition"]: s for m in inputs["machines"] for s in m["steps"]}
        check = steps["check parcel"]
        self.assertEqual((check["trigger"], check["subjectPosition"]), ("ClerkCodeIdentifiesDispatch", 2))
        self.assertEqual(check["sqlSubject"], ['"Dispatch"', '"Dispatch"'])
        admit = steps["admit badge"]
        self.assertEqual((admit["trigger"], admit["subjectPosition"]), ("BadgeOpensTurnstile", 2))
        self.assertEqual(admit["sqlSubject"], ['"BadgeOpensTurnstile"', '"Turnstile"'])
        self.assertEqual((admit["source"], admit["target"]), ("latched", "unlatched"))
        print("Recovered", len(result["implications"]), "implications.", flush=True)
        program = result["program"]
        self.assertEqual(set(program), {"uniqueness", "mandatory", "rules", "tests",
                                        "literals", "external", "subsets", "aggregates"})
        self.assertTrue(all(n > 0 for n in program.values()), program)
        self.assertGreater(program["rules"], len(result["implications"]))
        key_id = "ParcelHasParcelNote.uc.1"
        self.assertEqual(result["keys"].count(["ParcelHasParcelNote", [0]]), 1)
        occurrences = [n for k, n in dict(cells)["ConstraintOccursAtDeclarationOrder"] if k == key_id]
        self.assertEqual(len(set(occurrences)), 2)
        self.assertGreater(program["uniqueness"], len(result["keys"]))
        self.assertEqual(result, replay([[k, vs[::-1]] for k, vs in cells[::-1]]))
        # Several distinct constraints may span the same role, even
        # with the same classification. Each occurrence names its owner.
        more = json.loads(json.dumps(cells))
        rels = dict(more)
        role = "FactTypeHasRole.2"
        pos = max(int(row[1]) for k in ("ConstraintOccursAtDeclarationOrder",
                  "RolePathHasDeclarationOrder", "ValueRangeHasDeclarationOrder") for row in rels[k])
        order = max(int(n) for _, n in rels["ConstraintHasDeclarationOrder"])
        for i, c in enumerate(("also required", "another requirement"), 1):
            rels["ConstraintIsOfConstraintType"].append([c, "MC"])
            rels["ConstraintHasModalityOfModalityType"].append([c, "Alethic"])
            rels["ConstraintHasDeclarationOrder"].append([c, str(order + i)])
            rels["ConstraintOccursAtDeclarationOrder"].append([c, str(pos + i)])
            rels["ConstraintSpan"].append([c, role])
            rels["ConstraintSpanHasSequenceNumber"].append([c + "." + role, "1"])
            rels["ConstraintSpanHasPosition"].append([c + "." + role, "1"])
        many = replay(more)
        self.assertEqual(many["program"]["mandatory"], program["mandatory"] + 2)
        self.assertEqual(many["mandatory"].count(["FactTypeHasRole", 1]), 3)
        for c in ("also required", "another requirement"):
            self.assertIn([c, ["FactTypeHasRole", 1]], many["mandatoryById"])
        self.assertEqual(many, replay([[k, vs[::-1]] for k, vs in more[::-1]]))
        # Within one constraint the pair is still unique.
        rels["ConstraintSpan"].append(["also required", role])
        replay(more, "invalid internal span")
        # Independence alone determines whether references need a table
        # and whether the disjunction of optional roles must be checked.
        marked = dict(cells)["ObjectTypeIsIndependent"]
        marked.remove(["Campus"])
        dependent = replay(cells)
        self.assertEqual(dependent["program"]["tests"], program["tests"] + 1)
        self.assertNotIn("Campus", dependent["inputs"]["independent"])
        self.assertNotIn("Campus", {k for k, _, _ in dependent["rmap"]})
        self.assertEqual(dependent["keys"], result["keys"])
        marked.append(["Campus"])
        marked.append(["Visitor"])
        self.assertEqual(replay(cells)["program"]["tests"], program["tests"] - 1)
        marked.pop()
        marked.append(["Object Type"])
        replay(cells, "invalid independence declaration")
        marked.pop()
        print("Full program", program, flush=True)
        print("Rebuilt", len(dict(cells)["FactTypeHasDeclarationOrder"]), "fact types,",
              len(result["keys"]), "keys,", len(result["mandatory"]), "mandatory roles,",
              len(tables), "tables and", len(nav), "patterns.", flush=True)
        # No position or owner may be inferred from the spelling of a role id.
        opaque = json.loads(json.dumps(cells).replace(ft + ".1", "dispatch-subject"))
        self.assertEqual(result, replay(opaque))
        # Exactly one declaration changes. No constraint row, span or rule
        # text changes, and the former refusal now supplies the missing fact.
        label = "ParcelIsSealed"
        [[c, _, _, _]] = [row for row in result["implications"] if row[2] == label]
        self.assertIn([c, "SS", label, "check"], result["implications"])
        marks = dict(cells)["FactTypeHasDerivationMode"]
        marks.append([label, "fully-derived"])
        changed = replay(cells)
        self.assertIn([c, "SS", label, "fill"], changed["implications"])
        self.assertIn(label, places)
        self.assertNotIn(label, dict(changed["inputs"]["places"]))
        self.assertNotIn(label, dict(changed["inputs"]["filing"]))
        self.assertEqual(changed["program"]["rules"], program["rules"] + 1)
        self.assertEqual(changed["program"]["tests"], program["tests"] - 1)
        marks.append([label, "semi-derived"])
        replay(cells, "invalid derivation mode")
        marks.pop()
        marks.pop()
        # Neither a missing shared position nor a non-singleton value may
        # silently broaden a comparison.
        spans = dict(cells)["ConstraintSpanHasPosition"]
        slot = next(row for row in spans if row[0] == c + ".ParcelIsScanned.1")
        slot[1] = "2"
        replay(cells, "unbound or ambiguous arguments")
        slot[1] = "1"
        bounds = dict(cells)["BoundHasClusivity"]
        bound = next(row for row in bounds if "RoleIsFunctional" in row[0])
        bound[1] = "exclusive"
        replay(cells, "expected a singleton range")
        bound[1] = "inclusive"
        # A repeated fact type must retain each visit and argument separately.
        steps = dict(cells)["PathStepIsInRolePath"]
        reads = dict(dict(cells)["PathStepReadsFactType"])
        by_path = {}
        for step, path in steps:
            if step in reads:
                by_path.setdefault((path, reads[step]), []).append(step)
        repeats = next(v for v in by_path.values() if len(v) > 1)
        args = dict(cells)["PathStepBindsVariableNumberAtPosition"]
        missing = next(row for row in args if row[0] in repeats)
        args.remove(missing)
        replay(cells, "incomplete arguments")
        args.append(missing)
        visits = dict(cells)["ConstraintVisitsFactTypeAtDeclarationOrder"]
        missing = visits.pop()
        replay(cells, "incomplete steps")
        visits.append(missing)
        occurrences = dict(cells)["ConstraintOccursAtDeclarationOrder"]
        occurrences.append(occurrences[0])
        replay(cells, "two occurrences at one Declaration Order")
        occurrences.pop()
        # Span order disambiguates the physical key, independently of reading positions.
        order = dict(cells)["ConstraintSpanHasPosition"]
        compound = "RoleHasPositionInReading"
        key = [ks for k, ks in result["keys"] if k == compound][0]
        pieces = [row for row in order if row[0].startswith(compound + ".uc.1.")]
        self.assertEqual(len(pieces), 2)
        pieces[0][1], pieces[1][1] = pieces[1][1], pieces[0][1]
        changed = replay(cells)
        self.assertIn([compound, key[::-1]], changed["keys"])
        self.assertEqual(result["readings"], changed["readings"])
        pieces[0][1], pieces[1][1] = pieces[1][1], pieces[0][1]
        positions = dict(cells)["RoleHasPositionInReading"]
        missing = next(row for row in positions if row[2] == ft + ".alt.1")
        positions.remove(missing)
        replay(cells, "incomplete roles or readings")
        positions.append(missing)
        spans = dict(cells)["ConstraintSpan"]
        next(row for row in spans if row[0] == ft + ".uc.1")[1] = "ParcelHasParcelCode.1"
        replay(cells, "invalid span numbering")

    def mode(self, value, connection="trial.depot"):
        result = self.call("assert", [["DomainConnectsToFederationHasSendMode", connection, value]])
        self.assertEqual(result[0], "committed", result)
        self.assertEqual(self.server.calls, [])

    def release(self, note=None):
        rows = [
            ["DispatchConcernsParcel", "d1", "p1"],
            ["ParcelHasParcelCode", "p1", "A{47}"],
            ["DispatchIsReleased", "d1"],
        ]
        if note is not None:
            rows.append(["ParcelHasParcelNote", "p1", note])
        return self.call("assert", rows)

    def test_no_mode(self):
        result = self.release()
        self.assertEqual(result[0], "committed")
        facts = self.facts("d1")
        self.assertEqual(facts["ObjectTypeInstanceIsCurrentlyInStatus"], [["d1", "released"]])
        self.assertEqual(self.call("actions", "d1"), [])
        self.assertEqual(facts["ObjectTypeInstanceHasPassedTransition"], [["d1", "release parcel"]])
        self.assertEqual(facts["PredicateIsOwedForObjectTypeInstance"], [["tell depot", "d1"]])
        self.assertNotIn("PredicateIsPerformedForObjectTypeInstance", facts)
        self.assertNotIn("ParcelHasReceiptCode", self.facts("p1"))
        self.assertNotIn("ResponseAnswersFunction", self.facts("tell depot"))
        self.assertEqual(self.server.calls, [])

    def test_refused_write(self):
        self.mode("live")
        result = self.call("assert", [
            ["DispatchConcernsParcel", "d1", "p1"], ["DispatchConcernsParcel", "d1", "p2"],
            ["DispatchIsReleased", "d1"],
        ])
        self.assertEqual(result[0], "refused", result)
        self.assertNotIn("ObjectTypeInstanceHasPassedTransition", self.facts("d1"))
        self.assertEqual(self.server.calls, [])

    def effect(self, result):
        self.assertEqual(result[0], "committed", result)
        self.assertEqual(result[-1][0], "effects", result)
        self.assertEqual(len(result[-1][1]), 1, result)
        return result[-1][1][0]

    def check_performed(self, result, outcome):
        entry = self.effect(result)
        self.assertEqual(entry[:3], ["tell depot", "d1", outcome])
        trigger = self.facts("d1")
        self.assertEqual(trigger["PredicateIsPerformedForObjectTypeInstance"], [["tell depot", "d1"]])
        self.assertNotIn("PredicateIsOwedForObjectTypeInstance", trigger)
        parcel = self.facts("p1")
        expected = {
            "ParcelHasReceiptCode": [["p1", "ok-73"]],
            "ParcelIsAccepted": [["p1"]],
            "ParcelIsDeliveredByFederation": [["p1", "depot"]],
        }
        for name, rows in expected.items():
            self.assertEqual(parcel.get(name, []), rows if outcome == "sent" else [], parcel)
            self.assertNotIn(name, trigger)
        # Both are mapped. Neither has permission to create an event.
        self.assertNotIn("ParcelIsExempt", parcel)
        self.assertNotIn("ParcelHasExtraCode", parcel)
        return entry

    def test_dry(self):
        self.mode("dry")
        entry = self.check_performed(self.release(), "dry")
        self.assertNotIn("ResponseAnswersFunction", self.facts("tell depot"))
        self.assertEqual(self.server.calls, [])
        request = json.loads(entry[3])
        self.assertEqual(request["method"], "POST")
        self.assertEqual(request["address"], self.url + "/receive")
        self.assertEqual(json.loads(request["body"]), {"label": "Parcel A{47}"})
        self.assertCountEqual(entry[4], [["ParcelIsAccepted", "p1"],
                                         ["ParcelIsDeliveredByFederation", "p1", "depot"]])

    def test_sync_dry_preview(self):
        # The connector belongs to trial. The first connection to inbox has no mode.
        self.mode("live", "trial.inbox")
        self.mode("dry", "trial.depot")
        ready = self.call("assert", [["DispatchConcernsParcel", "d1", "p1"], ["ParcelHasParcelCode", "p1", "A47"]])
        self.assertEqual(ready[0], "committed", ready)
        pages, cursor = self.call("sync", "releases")
        self.assertEqual(self.server.calls, [("GET", "/releases", "")], pages)
        self.assertEqual(cursor, [])
        self.assertEqual(len(pages), 1, pages)
        self.assertEqual(pages[0][:2], ["page", self.url + "/releases"])
        entry = self.check_performed(pages[0][2], "dry")
        request = json.loads(entry[3])
        self.assertEqual((request["method"], request["address"]), ("POST", self.url + "/receive"))
        self.assertEqual(json.loads(request["body"]), {"label": "Parcel A47"})

    def test_live(self):
        self.mode("live")
        note = "Line one\nLine {code}"
        entry = self.check_performed(self.release(note), "sent")
        self.assertEqual(entry[3], "201")
        self.assertEqual(len(self.facts("tell depot")["ResponseAnswersFunction"]), 1)
        self.assertEqual(len(self.server.calls), 1)
        method, path, body = self.server.calls[0]
        self.assertEqual((method, path), ("POST", "/receive"))
        self.assertEqual(json.loads(body), {"label": "Parcel A{47}\n{x} > Line one\n> Line {code}"})
        # A replay after a restart must not send the same call a second time.
        self.stop_host()
        self.assertEqual(self.release(note)[0], "committed")
        self.assertEqual(len(self.server.calls), 1)

    def test_missing_credential(self):
        self.mode("live", "trial.vault")
        result = self.call("assert", [["DispatchIsArchived", "d2"]])
        self.assertEqual(self.effect(result), ["file parcel", "d2", "refused", "missing Secret Reference"])
        facts = self.facts("d2")
        self.assertEqual(facts["PredicateIsOwedForObjectTypeInstance"], [["file parcel", "d2"]])
        self.assertNotIn("PredicateIsPerformedForObjectTypeInstance", facts)
        self.assertEqual(self.server.calls, [])

    def test_credential_given_to_a_verb(self):
        # A Secret Reference is kept as the Function it is stored through makes it, whatever writes it, and is open in
        # the call alone.
        carries, token = "DomainConnectsToFederationCarriesSecretReference", "the vault's {token}"
        given = [[carries, "trial.vault", token]]
        answers = [self.call("assert", given), self.call("query", carries), self.call("facts")]
        self.assertEqual(answers[0][0], "committed", answers[0])
        [[connection, sealed]] = answers[1]
        self.assertEqual(connection, "trial.vault")
        # One text is one ciphertext, so the fact given again is the one that is held.
        self.assertEqual(self.call("assert", given)[:3], ["committed", [], []])
        self.assertEqual(self.call("query", carries), answers[1])
        self.mode("live", "trial.vault")
        answers.append(self.call("assert", [["DispatchIsArchived", "d2"]]))
        self.assertEqual(self.effect(answers[-1])[:3], ["file parcel", "d2", "sent"])
        self.assertEqual(self.server.credentials, [token])
        # It is withdrawn as it was given, and by what is held.
        for held in token, sealed:
            answers.append(self.call("retract", [["Domain Connects To Federation", "trial.vault"], [carries, held]]))
            self.assertEqual(answers[-1][0], "committed", answers[-1])
            self.assertEqual(self.call("query", carries), [])
            self.assertEqual(self.call("assert", given)[0], "committed")
            self.assertEqual(self.call("query", carries), answers[1])
        self.assertNotIn(token, json.dumps(answers))
        self.stop_host()
        self.assertNotIn(token.encode(), (self.store / "store.db").read_bytes())

    def test_failure(self):
        self.server.code = 503
        self.mode("live")
        entry = self.check_performed(self.release(), "failed")
        self.assertEqual(entry[3], "503")
        self.assertEqual(self.release()[0], "committed")
        self.assertEqual(len(self.server.calls), 1)

    def ship(self, crate):
        return self.effect(self.call("assert", [["CrateHasCrateCode", crate, "K-" + crate], ["CrateIsShipped", crate]]))

    def responses(self, function):
        codes = [self.facts(r)["ResponseHasHTTPStatusCode"][0][1]
                 for r, _ in self.facts(function).get("ResponseAnswersFunction", [])]
        return sorted(codes)

    def test_idempotent_call_is_made_again(self):
        self.assertIn("FunctionIsIdempotent", self.facts("send crate"))
        self.assertIn("FunctionIsIdempotent", self.facts("read trace"))
        self.assertNotIn("FunctionIsIdempotent", self.facts("tell depot"))
        self.mode("live")
        self.server.codes = [503, 429]
        self.assertEqual(self.ship("c1")[:4], ["send crate", "c1", "sent", "201"])
        self.assertEqual(self.server.keys, ["K-c1"] * 3)
        self.assertEqual(self.responses("send crate"), ["201", "429", "503"])
        # The attempts are bounded, and a call that arrived is owed no more.
        self.server.code = 503
        self.assertEqual(self.ship("c2")[:4], ["send crate", "c2", "failed", "503"])
        self.assertEqual(self.server.keys, ["K-c1"] * 3 + ["K-c2"] * 3)
        self.assertNotIn("PredicateIsOwedForObjectTypeInstance", self.facts("c2"))
        # Neither is an answer that asks for no other attempt.
        self.server.code = 422
        self.assertEqual(self.ship("c3")[:4], ["send crate", "c3", "failed", "422"])
        self.assertEqual(self.server.keys[6:], ["K-c3"])

    def test_call_cut_off_is_not_made_again(self):
        # A host that stops while a call is out has written the receipt before it. Whether the call arrived nobody knows,
        # so no later write makes it a second time. A person who knows better says that it is owed.
        self.mode("live")
        self.server.held = threading.Event()
        self.addCleanup(lambda: setattr(self.server, "held", None))
        said = [["CrateHasCrateCode", "c1", "K-c1"], ["CrateIsShipped", "c1"]]
        self.host.stdin.write(json.dumps({"jsonrpc": "2.0", "id": 2, "method": "tools/call",
                                          "params": {"name": "assert", "arguments": {"args": [said]}}}) + "\n")
        self.host.stdin.flush()
        for _ in range(300):
            if self.server.calls:
                break
            time.sleep(0.1)
        self.assertEqual(len(self.server.calls), 1)
        self.host.kill()
        self.host.communicate()
        self.timeout.cancel()
        self.host = None
        self.server.held.set()
        self.server.held = None
        facts = self.facts("c1")
        self.assertEqual(facts["CrateIsShipped"], [["c1"]])
        self.assertEqual(facts["PredicateIsPerformedForObjectTypeInstance"], [["send crate", "c1"]])
        self.assertNotIn("PredicateIsOwedForObjectTypeInstance", facts)
        self.assertEqual(self.ship("c2")[:4], ["send crate", "c2", "sent", "201"])
        self.assertEqual(self.server.keys, ["K-c2"])
        again = self.effect(self.call("assert", [["PredicateIsOwedForObjectTypeInstance", "send crate", "c1"]]))
        self.assertEqual(again[:4], ["send crate", "c1", "sent", "201"])
        self.assertEqual(self.server.keys, ["K-c2", "K-c1"])

    def test_two_hosts_make_a_call_once(self):
        # Two hosts serve one store. One of them has two calls to make and waits on the first. A write at the other
        # makes the second meanwhile, and then the first host finds it made.
        self.mode("live")
        self.server.held = first = threading.Event()
        self.addCleanup(first.set)
        said = [f for c in ("c1", "c2") for f in (["CrateHasCrateCode", c, "K-" + c], ["CrateIsShipped", c])]
        self.host.stdin.write(json.dumps({"jsonrpc": "2.0", "id": 2, "method": "tools/call",
                                          "params": {"name": "assert", "arguments": {"args": [said]}}}) + "\n")
        self.host.stdin.flush()
        for _ in range(300):
            if self.server.calls:
                break
            time.sleep(0.1)
        self.assertEqual(len(self.server.calls), 1)
        self.server.held = None
        waiting, timeout, self.host = self.host, self.timeout, None
        self.addCleanup(waiting.kill)
        [other] = self.effects(["CrateHasCrateCode", "c9", "K-c9"])
        self.assertEqual(other, ["send crate", "c2", "sent", "201"])
        first.set()
        answer = json.loads(json.loads(waiting.stdout.readline())["result"]["content"][0]["text"])
        timeout.cancel()
        waiting.communicate()
        entries = [e[:4] for e in dict(r for r in answer[1:] if len(r) == 2 and r[0] == "effects")["effects"]]
        self.assertEqual(entries, [["send crate", "c1", "sent", "201"], ["send crate", "c2", "refused", "it is made already"]])
        self.assertEqual(sorted(self.server.keys), ["K-c1", "K-c2"])
        self.assertNotIn("PredicateIsOwedForObjectTypeInstance", self.facts("c2"))
        self.assertEqual(self.facts("c2")["PredicateIsPerformedForObjectTypeInstance"], [["send crate", "c2"]])

    def test_a_waiting_call_holds_up_nobody(self):
        # While a call waits for its service, the same host answers what else it is asked, and takes writes.
        self.mode("live")
        self.server.held = first = threading.Event()
        self.addCleanup(first.set)

        def ask(n, verb, args):
            self.host.stdin.write(json.dumps({"jsonrpc": "2.0", "id": n, "method": "tools/call",
                                              "params": {"name": verb, "arguments": {"args": args}}}) + "\n")
            self.host.stdin.flush()

        def answer():
            said = json.loads(self.host.stdout.readline())
            return said["id"], json.loads(said["result"]["content"][0]["text"])

        ask(2, "assert", [[["CrateHasCrateCode", "c1", "K-c1"], ["CrateIsShipped", "c1"]]])
        for _ in range(300):
            if self.server.calls:
                break
            time.sleep(0.1)
        self.assertEqual(len(self.server.calls), 1)
        self.server.held = None
        ask(3, "query", ["CrateIsShipped"])
        ask(4, "assert", [[["CrateHasCrateCode", "c9", "K-c9"]]])
        ask(5, "query", ["CrateHasCrateCode"])
        self.assertEqual(answer(), (3, [["c1"]]))
        n, written = answer()
        self.assertEqual((n, written[0]), (4, "committed"))
        n, codes = answer()
        self.assertEqual((n, sorted(codes)), (5, [["c1", "K-c1"], ["c9", "K-c9"]]))
        first.set()
        n, sent = answer()
        self.assertEqual((n, sent[0]), (2, "committed"))
        self.assertEqual([e[:4] for e in dict(r for r in sent[1:] if len(r) == 2 and r[0] == "effects")["effects"]],
                         [["send crate", "c1", "sent", "201"]])
        self.assertEqual(self.server.keys, ["K-c1"])
        self.assertEqual(self.facts("c1")["PredicateIsPerformedForObjectTypeInstance"], [["send crate", "c1"]])

    def test_unreached_call_is_owed(self):
        self.mode("live", "trial.yard")
        entry = self.effect(self.call("assert", [["CrateIsReturned", "c1"]]))
        self.assertEqual(entry[:3], ["take back", "c1", "refused"])
        self.assertTrue(entry[3].startswith("not reached: "), entry)
        facts = self.facts("c1")
        self.assertEqual(facts["PredicateIsOwedForObjectTypeInstance"], [["take back", "c1"]])
        self.assertNotIn("PredicateIsPerformedForObjectTypeInstance", facts)
        self.assertNotIn("ResponseAnswersFunction", self.facts("take back"))
        # The next write makes the call once something listens there, and makes it once.
        yard = HTTPServer(self.yard, Depot)
        yard.calls, yard.keys, yard.codes, yard.credentials, yard.code = [], [], [], [], 201
        self.addCleanup(yard.server_close)
        threading.Thread(target=yard.serve_forever, daemon=True).start()
        self.addCleanup(yard.shutdown)
        entry = self.effect(self.call("assert", [["CrateHasCrateCode", "c1", "later"]]))
        self.assertEqual(entry[:4], ["take back", "c1", "sent", "201"])
        self.assertEqual(self.call("assert", [["CrateHasCrateCode", "c4", "last"]])[0], "committed")
        self.assertEqual(len(yard.calls), 1)
        self.assertNotIn("PredicateIsOwedForObjectTypeInstance", self.facts("c1"))

    def effects(self, *facts):
        result = self.call("assert", list(facts))
        self.assertEqual(result[0], "committed", result)
        return [e[:4] for e in dict(r for r in result[1:] if len(r) == 2 and r[0] == "effects").get("effects", [])]

    def test_what_rules_decide_is_left_out(self):
        # Where a rule concludes no value there is nothing to send. A template with a value that is entered has a gap.
        self.mode("live")

        def pack(crate, *said):
            facts = [["CrateHasCrateCode", crate, "K-" + crate], *([k, crate] for k in said), ["CrateIsPacked", crate]]
            return self.effect(self.call("assert", facts))[:4]
        self.assertEqual(pack("c1"), ["pack crate", "c1", "sent", "201"])
        self.assertEqual(pack("c2", "CrateIsFragile"), ["pack crate", "c2", "sent", "201"])
        self.assertEqual(pack("c3", "CrateIsFragile", "CrateIsRented", "CrateIsInsured"), ["pack crate", "c3", "sent", "201"])
        self.assertEqual(pack("c4", "CrateIsRented", "CrateIsInsured"), ["pack crate", "c4", "refused", "care"])
        # A role that the subject of the call plays is sent as the subject.
        self.assertEqual(self.server.keys, ["c1", "c2", "c3"])
        marks = lambda crate: {"Hold-On": f"<K-{crate}>", "top": f"up K-{crate}"}
        # A field said to be a number goes out as one, one said to be true or false as that, and a template's words as text.
        said = {"hall": "12", "size": {"width": 12, "slack": -0.5, "exact": True}, "stacked": False, "sealed": "true"}
        self.assertEqual([json.loads(body) for _, _, body in self.server.calls], [
            {"slip": "K-c1", **said}, {"slip": "K-c2", "marks": marks("c2"), **said},
            {"slip": "K-c3, K-c3", "marks": marks("c3"), "trail": {"last": "K-c3"}, **said}])

    def test_subject_is_named_in_the_path(self):
        # A pair of braces takes the query parameter of its name, as one segment of the path whatever the value holds.
        self.mode("live")
        said = [["CrateHasCrateCode", "c1", "K/1 ?+\u00e9"], ["CrateIsWeighed", "c1"]]
        self.assertEqual(self.effect(self.call("assert", said))[:4], ["weigh crate", "c1", "sent", "201"])
        self.assertEqual(self.server.calls[0][1], "/halls/north%20%26%20east/K%2F1%20%3F%2B%C3%A9/weight?unit=kg")
        self.assertEqual(self.effect(self.call("assert", [["CrateIsWeighed", "c2"]]))[:4],
                         ["weigh crate", "c2", "refused", "code"])
        self.assertEqual(len(self.server.calls), 1)

    def test_read_again_until_it_yields(self):
        self.mode("live")
        self.assertEqual(self.effects(["CrateIsTraced", "c1"])[0], ["read trace", "c1", "sent", "200"])
        self.assertEqual([c[1] for c in self.server.calls][:2], ["/trace", "/trace"])
        self.assertEqual(self.facts("c1")["CrateHasTraceCode"], [["c1", "T-9"]])

    def test_fact_calls(self):
        owed = lambda crate: [p for p, _ in self.facts(crate).get("PredicateIsOwedForObjectTypeInstance", [])]
        checks = lambda: [c for c in self.server.calls if c[1] == "/check"]
        check = lambda crate: ["check crate", crate, "sent", "201"]
        # What a build puts in the store calls nothing. A written fact does, and is owed until its connection has a mode.
        self.assertEqual(owed("seed-crate"), [])
        self.assertEqual(self.effects(["CrateIsChecked", "c0"], ["CrateHasTraceCode", "c0", "T-1"]), [])
        self.assertEqual((owed("c0"), checks()), (["check crate"], []))
        # A fact withdrawn before its call was made takes the call back, but where another fact asks for it too.
        drop = lambda crate, fact, value: self.assertEqual(
            self.call("retract", [["Crate", crate], [fact, value]])[0], "committed")
        self.assertEqual(self.effects(["CrateIsChecked", "c2"], ["CrateIsChecked", "c3"], ["CrateHasTraceCode", "c3", "T-3"]), [])
        self.assertEqual((owed("c2"), owed("c3")), (["check crate"], ["check crate"]))
        drop("c2", "CrateIsChecked", "T")
        drop("c3", "CrateIsChecked", "T")
        self.assertEqual((owed("c2"), owed("c3")), ([], ["check crate"]))
        drop("c3", "CrateHasTraceCode", "T-3")
        self.assertEqual(owed("c3"), [])
        # The write that makes the call makes it once for both of the facts.
        self.assertEqual(self.effects(["DomainConnectsToFederationHasSendMode", "trial.depot", "live"]), [check("c0")])
        self.assertEqual((owed("c0"), [json.loads(c[2]) for c in checks()]), ([], [{"trace": "T-1"}]))
        # A list in an answer is no value, and the rest of the answer is recorded.
        crate = self.facts("c0")
        self.assertEqual(crate["CrateHasCheckCode"], [["c0", "ok-73"]])
        self.assertNotIn("CrateHasPartCode", crate)
        # A list in the members of a list gives a fact for each of its own, beside what its member says.
        self.assertCountEqual(crate["CrateHasFlaw"], [["c0", "dent"], ["c0", "leak"]])
        self.assertCountEqual(self.call("query", "InspectorFindsFlaw"), [["Ann", "dent"], ["Eve", "dent"], ["Eve", "leak"]])
        # The answer to one call states a fact, and the one that a rule concludes from it makes the next.
        self.server.calls.clear()
        self.assertEqual(self.effects(["CrateIsTraced", "c1"]), [["read trace", "c1", "sent", "200"], check("c1")])
        self.assertEqual([c[1] for c in self.server.calls], ["/trace", "/trace", "/check"])
        # Stated again a fact calls nothing. Withdrawn and stated again it calls again.
        self.assertEqual(self.effects(["CrateIsChecked", "c0"]), [])
        self.assertEqual(self.call("retract", [["Crate", "c0"], ["CrateIsChecked", "T"]])[0], "committed")
        self.assertEqual(self.effects(["CrateIsChecked", "c0"]), [check("c0")])
        self.assertEqual((owed("c0"), len(checks())), ([], 2))

    def test_answer_replaces_what_an_earlier_one_said(self):
        # A fact type marked ** has its facts from the answer alone, so the later answer stands. Where the mark is ++,
        # a fact that someone entered stands over it.
        self.mode("live")
        held = lambda: [self.facts("c1").get(k) for k in ("CrateStandsInSlotMark", "CrateIsWeighedByName")]

        def check(slot, weigher):
            self.server.found = {"slot": slot, "weigher": weigher}
            self.call("retract", [["Crate", "c1"], ["CrateIsChecked", "T"]])
            entry = self.effect(self.call("assert", [["CrateHasTraceCode", "c1", "T-1"], ["CrateIsChecked", "c1"]]))
            self.assertEqual(entry[:5], ["check crate", "c1", "sent", "201", "committed"])
        self.addCleanup(lambda: delattr(self.server, "found"))
        check("A1", "Ann")
        self.assertEqual(held(), [[["c1", "A1"]], [["c1", "Ann"]]])
        check("A2", "Ann")
        self.assertEqual(held(), [[["c1", "A2"]], [["c1", "Ann"]]])
        self.assertEqual(self.call("query", "CrateStandsInSlotMark"), [["c1", "A2"]])
        # A caller has no place for the one, and may enter the other.
        self.assertEqual(self.call("assert", [["CrateStandsInSlotMark", "c2", "B1"]])[0], "refused")

    def test_missing_value(self):
        self.mode("live")
        result = self.call("assert", [["DispatchConcernsParcel", "d1", "p1"], ["DispatchIsReleased", "d1"]])
        self.assertEqual(self.effect(result)[:3], ["tell depot", "d1", "refused"])
        self.assertEqual(self.server.calls, [])
        self.assertEqual(self.facts("d1")["PredicateIsOwedForObjectTypeInstance"], [["tell depot", "d1"]])
        result = self.call("create", [["Parcel", "p1"], ["ParcelHasParcelCode", "A47"]])
        self.check_performed(result, "sent")
        self.assertEqual(len(self.server.calls), 1)

    def test_ordered_list(self):
        self.mode("live")
        result = self.call("assert", [
            ["ParcelContainsPiece", "p1", "a"], ["ParcelContainsPiece", "p1", "b"],
            ["ParcelContainsPiece", "p2", "other"],
            ["PieceHasPieceRank", "a", "10"], ["PieceHasPieceRank", "b", "09"],
            ["ParcelCarriesSlip", "p1", "x"], ["ParcelCarriesSlip", "p1", "y"],
            ["SlipHasSlipNumber", "x", "10"], ["SlipHasSlipNumber", "y", "9"],
            ["PieceHasPieceText", "a", "ale"], ["PieceHasPieceText", "b", "bread"],
            ["ParcelIsPacked", "p1"],
        ])
        self.assertEqual(self.effect(result)[:3], ["list pieces", "p1", "sent"])
        self.assertEqual(len(self.server.calls), 1)
        method, path, body = self.server.calls[0]
        self.assertEqual((method, path), ("POST", "/manifest"))
        manifest = json.loads(body)
        sentences = ["Parcel 'p1' contains Piece 'a'.", "Parcel 'p1' contains Piece 'b'."]
        self.assertCountEqual(manifest.pop("facts"), sentences)
        heading, *lines = manifest.pop("summary").split("\n")
        self.assertEqual(heading, "Parts")
        self.assertCountEqual(lines, sentences)
        # A list that rules alone decide is left out where they conclude nothing.
        # Numbers stand in the order of numbers, and any other value in the order of text.
        self.assertEqual(manifest, {"lines": [{"text": "bread"}, {"text": "ale"}],
                                    "slips": [{"number": "9"}, {"number": "10"}]})
        self.call("assert", [["ParcelContainsPiece", "p3", "c"], ["PieceHasPieceRank", "c", "01"],
                             ["PieceHasPieceText", "c", "fragile"], ["ParcelIsPacked", "p3"]])
        self.assertEqual(json.loads(self.server.calls[1][2])["care"], ["c"])

    def test_what_a_read_alone_gives(self):
        # A mark says how the facts another system gives are kept: ** come from there alone and give way to what is
        # read again, and what is entered of a fact type marked ++ stands over what is read.
        def read(*trays, **bindings):
            self.server.trays = [dict(zip(("id", "at", "keeper"), tray)) for tray in trays]
            [[_, _, answer, *_]], _ = self.call("sync", ["shelf list", bindings] if bindings else "shelf list")
            self.assertEqual(answer[0], "committed", answer)

        def held(name):
            return sorted(self.call("query", name))

        self.mode("live", "trial.inbox")
        moved = ["TrayStandsAtShelfMark", "t1", "A9"]
        self.assertEqual(self.call("assert", [moved]), ["refused", [["is derived, and not entered", [moved]]]])
        entered = self.call("assert", [["TrayHasKeeperName", "t2", "Eve"]])
        self.assertEqual(entered[0], "committed", entered)
        read(("t1", "A1", "Ann"), ("t2", "A2", "Bob"))
        self.assertEqual(held("TrayStandsAtShelfMark"), [["t1", "A1"], ["t2", "A2"]])
        self.assertEqual(held("TrayWasSeenBySource"), [["t1", "shelf list"], ["t2", "shelf list"]])
        self.assertEqual(held("TrayHasKeeperName"), [["t1", "Ann"], ["t2", "Eve"]])
        self.assertEqual(held("TrayIsAstray"), [])
        self.assertEqual(self.call("assert", [moved])[0], "refused")
        # What is read again gives way, what follows from it follows, and the rest stays. The Source names itself.
        read(("t1", "floor", "Cy"), source="another list")
        self.assertEqual(held("TrayStandsAtShelfMark"), [["t1", "floor"], ["t2", "A2"]])
        self.assertEqual(held("TrayWasSeenBySource"), [["t1", "shelf list"], ["t2", "shelf list"]])
        self.assertEqual(held("TrayHasKeeperName"), [["t1", "Ann"], ["t2", "Eve"]])
        self.assertEqual(held("TrayIsAstray"), [["t1"]])
        kept = self.call("facts")
        self.assertIn(["TrayStandsAtShelfMark", "t1", "floor"], kept)
        self.assertNotIn(["TrayStandsAtShelfMark", "t1", "A1"], kept)
        # The form offers what may be entered, with the value held, and what is entered there stands too.
        form = self.menu("Tray", "t1")["update"]
        self.assertEqual([(k, held) for k, _, held, _ in form["fields"]], [("TrayHasKeeperName", "Ann")])
        self.assertEqual(self.submit_form(form, {"TrayHasKeeperName": "Dee"})["status"], "200")
        read(("t1", "A3", "Cy"))
        self.assertEqual(held("TrayHasKeeperName"), [["t1", "Dee"], ["t2", "Eve"]])
        self.assertEqual(held("TrayStandsAtShelfMark"), [["t1", "A3"], ["t2", "A2"]])

    def test_what_a_read_gave_is_taken_back(self):
        # Nobody enters what a read alone gives, and what it gave can be taken back: fact by fact, and with the thing.
        self.mode("live", "trial.inbox")
        self.server.trays = [{"id": "t1", "at": "A1", "keeper": "Ann"}, {"id": "t2", "at": "A2", "keeper": "Bob"}]
        [[_, _, answer, *_]], _ = self.call("sync", "shelf list")
        self.assertEqual(answer[0], "committed", answer)
        held = lambda name: sorted(self.call("query", name))
        back = self.call("retract", [["Tray", "t1"], ["TrayStandsAtShelfMark", "A1"]])
        self.assertEqual(back[0], "committed", back)
        self.assertEqual(held("TrayStandsAtShelfMark"), [["t2", "A2"]])
        self.assertEqual(held("TrayWasSeenBySource"), [["t1", "shelf list"], ["t2", "shelf list"]])
        back = self.call("retract", [["Tray", "t2"]])
        self.assertEqual(back[0], "committed", back)
        self.assertEqual([held(name) for name in ("TrayStandsAtShelfMark", "TrayWasSeenBySource", "TrayHasKeeperName")],
                         [[], [["t1", "shelf list"]], [["t1", "Ann"]]])
        self.assertEqual(self.call("assert", [["TrayStandsAtShelfMark", "t2", "A2"]])[0], "refused")
        # A recipe in the place of the id takes back every thing it answers, in one step.
        self.server.trays = [{"id": f"t{i}", "at": f"B{i}", "keeper": "Ann"} for i in range(3, 9)]
        self.call("sync", "shelf list")
        self.assertEqual(len(held("TrayStandsAtShelfMark")), 6)
        stand = ["proj", "TrayStandsAtShelfMark", [1]]
        self.assertEqual(self.call("retract", [["Tray", stand], ["TrayHasKeeperName", "Ann"]])[0], "refused")
        self.assertEqual(self.call("retract", [["No Such Thing", stand]]),
                         ["refused", [["no object type", "No Such Thing"]]])
        back = self.call("retract", {"Tray": ["minus", stand, ["proj", ["sel", "TrayStandsAtShelfMark", 2, "B5"], [1]]]})
        self.assertEqual(back[0], "committed", back)
        self.assertEqual([held(name) for name in ("TrayStandsAtShelfMark", "TrayWasSeenBySource", "TrayHasKeeperName")],
                         [[["t5", "B5"]], [["t1", "shelf list"], ["t5", "shelf list"]], [["t1", "Ann"], ["t5", "Ann"]]])
        self.assertEqual(self.call("retract", [["Tray", ["proj", "TrayIsAstray", [1]]]])[:2], ["committed", []])

    def test_a_source_for_an_answer_alone(self):
        # What it reads is answered page by page to who asked, and the store keeps none of it, nor that it was read.
        ask = ["tray question", {"from": "10", "until": "20"}]
        [[kind, *_]], _ = self.call("sync", ask)
        self.assertEqual(kind, "not performed")
        self.mode("live", "trial.inbox")
        before = sorted(self.call("facts"))
        self.server.calls.clear()
        pages, cursor = self.call("sync", ask)
        self.assertEqual([(page[0], page[2][0]) for page in pages], [("page", "answered")] * 2)
        self.assertEqual([page[2][1] for page in pages], [
            [["TrayStandsAtShelfMark", [["t7", "A7"], ["t1", "C3"]]], ["TrayHasKeeperName", [["t7", "Ann"]]]],
            [["TrayStandsAtShelfMark", [["t8", "A8"]]], ["TrayHasKeeperName", []]]])
        self.assertEqual(cursor, [])
        self.assertEqual([parse_qs(urlsplit(path).query) for _, path, _ in self.server.calls],
                         [{"q": ["moved>=10 AND moved<20"]}, {"q": ["moved>=10 AND moved<20"], "after": ["p2"]}])
        self.assertEqual(sorted(self.call("facts")), before)
        self.assertEqual(self.call("query", "TrayStandsAtShelfMark"), [])
        refused = self.call("sync", "tray question")
        self.assertEqual(refused[0][0][0], "refused")

    def test_what_is_for_a_call_alone(self):
        # The facts that a call is told are left out of what a write and get answer, and a query finds them.
        kept, told = ["TrayHasKeeperName", "t7", "Eve"], ["TrayIsDescribedWithKeeperName", "t7", "Eve"]
        answer = self.call("assert", [kept])
        self.assertEqual(answer[0], "committed", answer)
        self.assertIn(kept, answer[1])
        self.assertNotIn(told, answer[1])
        self.assertIn("TrayHasKeeperName", self.facts("t7"))
        self.assertNotIn("TrayIsDescribedWithKeeperName", self.facts("t7"))
        self.assertEqual(self.call("query", "TrayIsDescribedWithKeeperName"), [told[1:]])
        answer = self.call("retract", [["Tray", "t7"], ["TrayHasKeeperName", "Eve"]])
        self.assertIn(kept, answer[2])
        self.assertNotIn(told, answer[2])

    def test_text_page_is_read(self):
        # An answer that is not JSON is text: the whole of it is a row, and so are its field lines and its listed links.
        self.mode("live", "trial.inbox")
        [[_, _, answer, *_]], _ = self.call("sync", ["page", {"name": "crates"}])
        self.assertEqual(answer[0], "committed", answer)
        held = lambda name: sorted(self.call("query", name))
        self.assertEqual(held("PageHasPageText"), [["crates", PAGE.replace("NAME", "crates")]])
        self.assertEqual(held("PageFieldReadsFieldText"), [["Last Updated", "May 1, 2026"], ["Star", "a * b"]])
        self.assertEqual(held("PageLinksToLink"), [["crates", "https://example.com/one"], ["crates", "https://example.com/two"]])
        self.assertEqual(held("LinkHasLinkText"), [["https://example.com/one", 'the "first", at C:\\new']])
        # Several are read in turn, each with its own answer.
        answers = self.call("sync", ["page", {"name": "carts"}], ["page", {"name": "crates"}], ["no page", {}])
        self.assertEqual([a[0][0][2][0] for a in answers[:2]], ["committed", "committed"])
        self.assertEqual(answers[2][0], "refused")
        self.assertEqual([p for p, _ in held("PageHasPageText")], ["carts", "crates"])

    @unittest.skipUnless(HOST == "java", "The Java host reads a mailbox.")
    def test_mailbox_is_read(self):
        # The Secret Reference names the INBOX file of a mail store, and the address a folder of the store.
        post = self.store / "post"
        (post / "All.sbd").mkdir(parents=True)

        def put(folder, key, sender, text, answers=None):
            letter = EmailMessage()
            letter["From"], letter["To"], letter["Message-ID"] = sender, "depot@example.com", f"<{key}>"
            letter["Date"] = "Sat, 26 Dec 2026 12:00:00 -0600"
            if answers:
                letter["In-Reply-To"] = f"<{answers}>"
            letter.set_content(text)
            box = mailbox.mbox(post / folder)
            box.add(letter)
            box.close()

        def read(folder, sender="ada@example.com"):
            [[_, _, answer, *_]], _ = self.call("sync", ["letters", {"folder": folder, "sender": sender}])
            return answer

        def refused(folder):
            [[kind, status, address, why]], _ = self.call("sync", ["letters", {"folder": folder, "sender": "ada@example.com"}])
            self.assertEqual((kind, status), ("failed", "0"))
            self.assertTrue(address.startswith("https://post.example/"), address)
            self.assertNotIn(post.name, why)
            return why

        put("Inbox file", "l1@example.com", "Ada <Ada@example.com>", "The crate came open.\n\nOn Friday you wrote:\n> It left.\n",
            "l0@example.com")
        put("Inbox file", "l2@example.com", "bo@example.com", "Not asked for.")
        put("All.sbd/Sent Mail", "l3@example.com", "ada@example.com", "It left on Friday.")
        self.mode("live", "trial.post")
        self.assertEqual(refused("INBOX"), "not sent: the connection carries no Secret Reference that names a mailbox")
        said = self.call("assert", [["DomainConnectsToFederationCarriesSecretReference", "trial.post", str(post / "Inbox file")]])
        self.assertEqual(said[0], "committed", said)
        self.assertEqual(read("INBOX")[0], "committed")
        self.assertEqual(self.call("query", "LetterSaysLetterText"), [["l1@example.com", "The crate came open."]])
        self.assertEqual(self.call("query", "LetterAnswersLetterMark"), [["l1@example.com", "l0@example.com"]])
        self.assertEqual(self.call("query", "LetterWasSentAtTimestamp"), [["l1@example.com", "2026-12-26T18:00:00Z"]])
        self.assertEqual(read("All.sbd/Sent Mail")[0], "committed")
        self.assertIn(["l3@example.com", "It left on Friday."], self.call("query", "LetterSaysLetterText"))
        self.assertEqual(refused("Drafts"), "not sent: the mail store has no folder Drafts")
        self.assertEqual(refused("../store.db"), "not sent: the mail store has no folder ../store.db")
        self.assertEqual(self.server.calls, [])

    def test_payload_read(self):
        self.mode("live")
        self.server.first["opened"] = "2026-12-26 18:00:00.674981+00"
        result = self.call("sync", "Locker")
        self.assertEqual(len(self.server.calls), 2, result)
        self.assertEqual(self.server.calls[0], ("GET", "/lockers", ""))
        self.assertEqual(self.server.calls[1], ("GET", "/lockers?page=2", ""))
        first, second = self.facts("s1"), self.facts("s2")
        self.assertEqual(first["LockerHasLockerTier"], [["s1", "high"]])
        self.assertEqual(first["LockerHasLockerLabel"], [["s1", "door a"]])
        self.assertEqual(first["LockerIsActive"], [["s1"]])
        self.assertEqual(second["LockerHasLockerTier"], [["s2", "low"]])
        self.assertNotIn("LockerIsActive", second)
        self.assertEqual(first["LockerOpenedAtTimestamp"], [["s1", "2026-12-26T18:00:00Z"]])
        self.assertEqual(second["LockerOpenedAtTimestamp"], [["s2", "2026-12-26T10:00:00Z"]])
        # A time at another offset is no time that the store can keep as it is.
        self.server.first.update(tier="MIDDLE", active=False, opened="2026-12-26T18:00:00-06:00")
        refreshed = self.call("sync", ["Locker", {"id": "s1"}])
        self.assertEqual([c[0] for c in self.server.calls], ["GET"] * 3, refreshed)
        first = self.facts("s1")
        self.assertEqual(first["LockerHasLockerTier"], [["s1", "middle"]])
        self.assertNotIn("LockerIsActive", first)
        self.assertNotIn("LockerOpenedAtTimestamp", first)
        self.assertEqual(self.facts("s2")["LockerHasLockerTier"], [["s2", "low"]])

    def test_a_fact_that_was_not_fetched(self):
        """The service says no serial of a locker, which is unknown and breaks nothing; two serials break the sentence."""
        self.mode("live")
        self.call("sync", ["Locker", {"id": "s1"}])
        self.assertEqual(self.facts("s1")["LockerHasLockerTier"], [["s1", "high"]])
        self.assertEqual(self.call("assert", [["LockerHasLockerSerial", "s1", "n1"]])[0], "committed")
        refused = self.call("assert", [["LockerHasLockerSerial", "s1", "n2"]])
        self.assertEqual(refused[0], "refused")
        self.assertIn("Each Locker has exactly one Locker Serial.", json.dumps(refused))
        self.assertEqual(self.facts("s1")["LockerHasLockerSerial"], [["s1", "n1"]])

    def test_payload_write(self):
        self.mode("live")
        result = self.call("sync", ["Locker", {"id": "s1"}])
        self.assertEqual(len(self.server.calls), 1, result)
        result = self.call("replace", [["Locker", "s1"], ["LockerHasLockerTier", "low"],
                                       ["LockerHasLockerLabel", "local"]])
        self.assertEqual(self.effect(result), ["performed", "Locker", "s1", "200"])
        self.assertEqual(len(self.server.calls), 2, result)
        for (method, path, body), expected in zip(self.server.calls, ("GET", "PATCH")):
            self.assertEqual(method, expected)
            self.assertEqual(urlsplit(path).path, "/lockers")
            self.assertEqual(parse_qs(urlsplit(path).query), {"where[id][equals]": ["s1"]})
        # The tier has a declared inverse. The label has only a read filter.
        self.assertEqual(json.loads(self.server.calls[1][2]), {"tier": "LOW"})
        result = self.call("retract", [["Locker", "s1"], ["LockerIsActive", "T"]])
        self.assertEqual(self.effect(result), ["performed", "Locker", "s1", "200"])
        self.assertEqual(len(self.server.calls), 3, result)
        self.assertEqual(self.server.calls[-1][0], "PATCH")
        self.assertEqual(json.loads(self.server.calls[-1][2]), {"active": False})

    def test_payload_round_trip(self):
        self.mode("live")
        result = self.call("create", [["Locker", "s1"], ["LockerHasLockerTier", "Mixed"]])
        self.assertEqual(self.effect(result)[:3], ["refused", "Locker", "s1"])
        self.assertEqual(self.server.calls, [])

    def test_another_app(self):
        """What another app of these readings holds is read from its page of the thing, by the names of the fact types."""
        self.mode("live", "trial.harbor")
        # The page as an app serves it, with a thing's facts filled in.
        said = self.call("assert", [["HarborGateHasGateNote", "g1", "ours"]])
        self.assertEqual(said[0], "committed", said)
        page = dict(self.call("resource", ["HarborGate", "g1"]))
        self.assertEqual((page["kind"], page["facts"]), ("item", [["HarborGateHasGateNote", [["g1", "ours"]]]]))
        page["facts"] = [["HarborGateHasGateKeeper", [["g1", "Ada {1}"]]], ["HarborGateIsOpen", [["g1"]]],
                         ["HarborGateHasGateWidth", [["g1", "4"]]], ["HarborGateIsQuiet", [["g1"]]],
                         ["HarborGateServesHarborGate", [["g0", "g1"]]]]
        self.server.gate = page
        said = self.call("sync", ["Harbor Gate", {"id": "g1"}])
        self.assertEqual(self.server.calls, [("GET", "/harbor/HarborGate/g1", "")], said)
        self.assertIn("committed", str(said))
        self.assertEqual(self.server.accepts, "application/json")
        held = self.facts("g1")
        self.assertEqual(held["HarborGateHasGateKeeper"], [["g1", "Ada {1}"]])
        self.assertEqual(held["HarborGateIsOpen"], [["g1"]])
        self.assertNotIn("HarborGateIsQuiet", held)
        # A fact type without a mark is this app's own.
        self.assertNotIn("HarborGateHasGateWidth", held)
        # What was entered here stands, whether the page is silent or says another.
        self.assertEqual(held["HarborGateHasGateNote"], [["g1", "ours"]])
        page["facts"].append(["HarborGateHasGateNote", [["g1", "theirs"]]])
        self.call("sync", ["Harbor Gate", {"id": "g1"}])
        self.assertEqual(self.facts("g1")["HarborGateHasGateNote"], [["g1", "ours"]])
        self.assertEqual(self.call("retract", [["Harbor Gate", "g1"], ["HarborGateHasGateNote", "ours"]])[0], "committed")
        # What the page no longer says is gone, and what a rule here gives is concluded here.
        page["facts"] = [["HarborGateHasGateKeeper", [["g1", "Bo"]]]]
        self.call("sync", ["Harbor Gate", {"id": "g1"}])
        self.assertEqual(self.facts("g1")["HarborGateIsQuiet"], [["g1"]])
        page["facts"].append(["HarborGateHasGateNote", [["g1", "wet"]]])
        self.call("sync", ["Harbor Gate", {"id": "g1"}])
        held = self.facts("g1")
        self.assertEqual((held["HarborGateHasGateKeeper"], held["HarborGateHasGateNote"]), ([["g1", "Bo"]], [["g1", "wet"]]))
        self.assertNotIn("HarborGateIsOpen", held)
        self.assertNotIn("HarborGateIsQuiet", held)
        # A page of another kind, and a thing the other app does not have, change nothing.
        self.server.gate = {**page, "kind": "collection", "links": [["g1", ["HarborGate", "g1"]]], "facts": []}
        self.call("sync", ["Harbor Gate", {"id": "g1"}])
        self.assertIn("failed", str(self.call("sync", ["Harbor Gate", {"id": "g2"}])))
        self.assertEqual(self.facts("g1")["HarborGateHasGateKeeper"], [["g1", "Bo"]])

    def test_path(self):
        self.mode("live", "trial.annex")
        result = self.call("sync", ["Bay", {"id": "b1"}])
        self.assertEqual(self.server.calls, [("GET", "/bays/b1", "")], result)
        self.assertEqual(self.facts("b1")["BayIsAvailable"], [["b1"]])
        self.assertEqual(self.call("retract", [["Bay", "b1"], ["BayIsAvailable", "T"]])[0], "committed")
        self.assertEqual(len(self.server.calls), 1)


class PackageKey(unittest.TestCase):
    """An app that stores a value through a Function has its key in its package's .env."""

    rpc, call, stop_host = Effects.rpc, Effects.call, Effects.stop_host

    def test_key_of_a_package(self):
        build = CENSUS.parent.parent.resolve()
        self.root, self.host = build / ("key-" + os.urandom(12).hex()), None
        self.root.mkdir()
        self.addCleanup(shutil.rmtree, self.root)
        self.addCleanup(self.stop_host)
        package, self.store = self.root / "package", self.root / "compiled"
        package.mkdir()
        (package / "package.json").write_text("{}", encoding="utf-8")
        (package / "safes.md").write_text(
            "Domain 'safes' has Description 'What each safe opens with.'.\n\nSafe(.Name) is an entity type.\n"
            "Safe opens with Secret Reference.\n  Each Safe opens with at most one Secret Reference.\n", encoding="utf-8")
        mine, others, word = os.urandom(32).hex(), os.urandom(32).hex(), "open {sesame}"
        env = package / ".env"
        env.write_text(f"AREST_MASTER_KEY={mine}\n\nSafe 'a' opens with Secret Reference '{word}'.\n", encoding="utf-8")
        keys = ("SYSTEMROOT", "PATH", "TMP", "TEMP", "WINDIR", "JAVA_HOME")
        self.env = {k: os.environ[k] for k in keys if k in os.environ}
        self.env.update(AREST_BASE=str(ROOT / "lambda/base"), CENSUS_METAMODEL=str(ROOT / "metamodel"),
                        AREST_CENSUS=str(CENSUS.with_suffix(".exe") if os.name == "nt" else CENSUS))
        built = subprocess.run([*JAVA, "Compile", package, self.store], cwd=self.root, env=self.env, timeout=180,
                               capture_output=True, encoding="utf-8", errors="replace")
        self.assertEqual(built.returncode, 0, built.stderr[-1800:] + built.stdout[-500:])
        for said in built.stdout, built.stderr, (self.store / "app.lam").read_text(encoding="utf-8"):
            self.assertNotIn(mine, said)
            self.assertNotIn(word, said)
        opens = "SafeOpensWithSecretReference"
        [[_, sealed]] = self.call("query", opens)
        self.stop_host()

        def given(safe, **env):
            self.env.pop("AREST_MASTER_KEY", None)
            self.env.update(env)
            result = self.rpc("tools/call", {"name": "assert", "arguments": {"args": [[[opens, safe, word]]]}})
            held = dict(self.call("query", opens)).get(safe)
            self.stop_host()
            return result["isError"], held
        # The package's goes before the environment's, which goes before none.
        self.assertEqual(given("b"), (False, sealed))
        self.assertEqual(given("c", AREST_MASTER_KEY=others), (False, sealed))
        env.unlink()
        self.assertEqual(given("d", AREST_MASTER_KEY=mine), (False, sealed))
        refused, held = given("e", AREST_MASTER_KEY=others)
        self.assertFalse(refused)
        self.assertNotIn(held, (None, word, sealed))

    def test_a_dependency_that_is_not_there(self):
        """A package that names one is not read without it, for a compile would take its facts for withdrawn."""
        root = CENSUS.parent.parent.resolve() / ("needs-" + os.urandom(12).hex())
        self.addCleanup(shutil.rmtree, root)
        for folder in "app", "coins":
            (root / folder).mkdir(parents=True)
        (root / "app/facts.md").write_text("Coin 'c1' is counted.\n", encoding="utf-8")
        (root / "coins/coins.md").write_text("Coin(.Name) is an entity type.\nCoin is counted.\n", encoding="utf-8")

        def read(at):
            (root / "app/package.json").write_text(json.dumps({"dependencies": {"coins": "file:" + at}}), encoding="utf-8")
            return subprocess.run([CENSUS, root / "app"], cwd=root, capture_output=True, encoding="utf-8", timeout=120,
                                  env=dict(os.environ, CENSUS_METAMODEL=str(ROOT / "metamodel")))
        without = read("../coins")
        self.assertNotEqual(without.returncode, 0)
        self.assertRegex(without.stdout + without.stderr, r"depends on the package \S+/coins, and no package\.json is there")
        (root / "coins/package.json").write_text("{}", encoding="utf-8")
        for at in "../coins", (root / "coins").as_posix():
            with self.subTest(at):
                self.assertEqual(read(at).returncode, 0)

    @unittest.skipUnless(HOST == "java", "Only the Java host asks a provider who a credential belongs to.")
    def test_a_server_of_one_app_knows_who_signs_in(self):
        """Where the User is a view of the provider's documents, a server of one app hands it the one the provider
        answers for a caller, so a grant to a role holds for whoever has that role there."""
        self.root, self.host = CENSUS.parent.parent.resolve() / ("lone-" + os.urandom(12).hex()), None
        server = HTTPServer(("127.0.0.1", 0), Depot)
        server.calls, server.keys, server.credentials = [], [], []
        server.people = {"key boss": {"id": "u-1", "role": "ADMIN"}, "key guest": {"id": "u-2", "role": "USER"}}
        self.addCleanup(server.server_close)
        threading.Thread(target=server.serve_forever, daemon=True).start()
        self.addCleanup(server.shutdown)
        package, self.store = self.root / "package", self.root / "compiled"
        package.mkdir(parents=True)
        self.addCleanup(shutil.rmtree, self.root)
        self.addCleanup(self.stop_host)
        (package / "package.json").write_text("{}", encoding="utf-8")
        address = f"http://127.0.0.1:{server.server_port}"
        (package / "coins.md").write_text(
            "Domain 'coins' has Description 'What only an admin sees.'.\n\nCoin(.Name) is an entity type.\nCoin is counted.\n"
            f"Coin 'c1' is counted.\nFederation 'staff' has URL '{address}'.\nFederation 'staff' speaks REST Dialect 'payload'.\n"
            "Object Type 'User' is backed by Federation 'staff'.\nObject Type 'User' has URI '/users'.\n"
            "Object Type 'User' is identified at JSON Path 'id'.\n"
            "Fact Type 'User has Access Role' is federated at JSON Path 'role|lower'.\n"
            "+ User is authenticated if that User has Access Role 'admin'.\n"
            "Access Role 'admin' is authorized for Permission 'read' on Function 'Coin'.\n", encoding="utf-8")
        keys = ("SYSTEMROOT", "PATH", "TMP", "TEMP", "WINDIR", "JAVA_HOME")
        self.env = {k: os.environ[k] for k in keys if k in os.environ}
        self.env.update(AREST_BASE=str(ROOT / "lambda/base"), CENSUS_METAMODEL=str(ROOT / "metamodel"),
                        AREST_CENSUS=str(CENSUS.with_suffix(".exe") if os.name == "nt" else CENSUS))
        built = subprocess.run([*JAVA, "Compile", package, self.store], cwd=self.root, env=self.env, timeout=180,
                               capture_output=True, encoding="utf-8", errors="replace")
        self.assertEqual(built.returncode, 0, built.stderr[-1800:] + built.stdout[-500:])
        self.env.update(AREST_LOGIN_URL=address + "/me")
        for who, status in ("key boss", "200"), ("key guest", "403"), ("key nobody", "403"):
            with self.subTest(who):
                self.env.update(AREST_LOGIN=who)
                self.assertEqual(dict(self.call("resource", ["Coin", "c1"]))["status"], status)
                self.stop_host()
        with closing(socket.socket()) as probe:
            probe.bind(("127.0.0.1", 0))
            port = probe.getsockname()[1]
        self.env.update(AREST_LOGIN="key nobody")
        host = subprocess.Popen([*JAVA, "Host", self.store, "--http", str(port)], cwd=self.root, env=self.env,
                                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        self.addCleanup(host.wait, 30)
        self.addCleanup(host.kill)

        def asked(key):
            browser = HTTPConnection("127.0.0.1", port, timeout=120)
            self.addCleanup(browser.close)
            browser.request("GET", "/Coin/c1", headers={"Accept": "application/json", **({"Authorization": key} if key else {})})
            return browser.getresponse().status
        for _ in range(240):
            try:
                asked(None)
                break
            except ConnectionError:
                time.sleep(0.5)
        self.assertEqual([asked(key) for key in ("key boss", "key guest", None)], [200, 403, 403])

    def test_a_thing_said_to_have_two(self):
        """The census names each fact that gives a second value where one is allowed, and no fact said twice alike."""
        root = CENSUS.parent.parent.resolve() / ("two-" + os.urandom(12).hex())
        self.addCleanup(shutil.rmtree, root)
        root.mkdir()
        (root / "package.json").write_text("{}", encoding="utf-8")
        (root / "coins.md").write_text("Coin(.Name) is an entity type.\nWeight is a value type.\nCoin has Weight.\n"
                                       "  Each Coin has at most one Weight.\nCoin 'c1' has Weight '3'.\nCoin 'c1' has "
                                       "Weight '4'.\nCoin 'c2' has Weight '3'.\nCoin 'c2' has Weight '3'.\n", encoding="utf-8")
        read = subprocess.run([CENSUS, root], cwd=root, capture_output=True, encoding="utf-8", timeout=120,
                              env=dict(os.environ, CENSUS_METAMODEL=str(ROOT / "metamodel")))
        self.assertEqual(read.returncode, 0)
        self.assertIn("facts said that break a uniqueness: 1\n", read.stdout)
        self.assertRegex(read.stdout, r"CoinHasWeight says of \[c1\] each of \[\[c1, [34]\], \[c1, [34]\]\]")

    def test_a_name_declared_in_two_ways(self):
        """The census names each type that two files declare with other identifications, or as an entity type in one and
        as a value type in the other, with the Domain of each. An entity type said without its identification agrees.
        A compile, which would store facts of two things under one name, stops with the names."""
        root = CENSUS.parent.parent.resolve() / ("names-" + os.urandom(12).hex())
        self.addCleanup(shutil.rmtree, root)
        root.mkdir()
        (root / "package.json").write_text("{}", encoding="utf-8")
        (root / "coins.md").write_text("Domain 'coins' has Description 'Coins.'.\nCoin(.Name) is an entity type.\n"
                                       "Mint(.Name) is an entity type.\nHue is a value type.\nCoin is from Mint.\nCoin has Hue.\n",
                                       encoding="utf-8")
        def read(more, **env):
            (root / "mints.md").write_text("Domain 'mints' has Description 'Mints.'.\n" + more, encoding="utf-8")
            return subprocess.run([CENSUS, root], cwd=root, capture_output=True, encoding="utf-8", timeout=120,
                                  env=dict(os.environ, CENSUS_METAMODEL=str(ROOT / "metamodel"), **env))
        said = read("Mint is an entity type.\nCoin(.Name) is an entity type.\nHue is a value type.\n")
        self.assertEqual((said.returncode, "names declared in two ways: 0\n" in said.stdout), (0, True), said.stderr)
        said = read("Mint(.id) is an entity type.\nHue(.Name) is an entity type.\n")
        self.assertIn("names declared in two ways: 2\n", said.stdout)
        self.assertIn("  is declared in two ways: Mint: `Mint(.Name) is an entity type` (Domain 'coins') and "
                      "`Mint(.id) is an entity type` (Domain 'mints')\n", said.stdout)
        self.assertIn("  is declared in two ways: Hue: `Hue is a value type` (Domain 'coins') and "
                      "`Hue(.Name) is an entity type` (Domain 'mints')\n", said.stdout)
        said = read("Hue(.Name) is an entity type.\n", CENSUS_EMIT=str(root / "app.lam"))
        self.assertNotEqual(said.returncode, 0)
        self.assertIn("One name stands for two things, so nothing is compiled: Hue.", said.stderr)
        self.assertIn("  is declared in two ways: Hue: ", said.stdout)

    def test_a_part_that_no_fact_fills(self):
        """A compile names each part of a call's body that stays empty whatever is known: a list or a sentence is found by
        the first role of its fact type, which what the call, or the element of its list, is about has to play."""
        root = CENSUS.parent.parent.resolve() / ("parts-" + os.urandom(12).hex())
        self.addCleanup(shutil.rmtree, root)
        root.mkdir()
        (root / "package.json").write_text("{}", encoding="utf-8")
        def read(more):
            (root / "trial.md").write_text(READINGS.replace("SERVER", "http://127.0.0.1:9") + more, encoding="utf-8")
            said = subprocess.run([CENSUS, root], cwd=root, capture_output=True, encoding="utf-8", timeout=240,
                                  env=dict(os.environ, CENSUS_METAMODEL=str(ROOT / "metamodel"),
                                           CENSUS_EMIT=str(root / "app.lam")))
            self.assertEqual(said.returncode, 0, said.stderr)
            return [line for line in said.stdout.splitlines() if "no fact can fill" in line]
        self.assertEqual(read(""), ["parts of a call's body that no fact can fill: 0"])
        late = ", whose first role is not played by what the call is about"
        self.assertEqual(read("""
Clerk is an entity type.
Clerk weighs Parcel.
Function 'list pieces' fills JSON Path 'by' with Body Template '{?#Clerk weighs Parcel}By {#Clerk weighs Parcel}{/#Clerk weighs Parcel}'.
Function 'list pieces' lists Fact Type 'Clerk weighs Parcel' at JSON Path 'clerks'.
Function 'list pieces' fills JSON Path 'lines.*.within' with Body Template '{#Parcel contains Piece}'.
Function 'list pieces' fills JSON Path 'lines.*.words' with Body Template '{#Piece has Piece Text}'.
"""), ["parts of a call's body that no fact can fill: 3",
       "  no fact can fill: list pieces at clerks: ClerkWeighsParcel" + late,
       "  no fact can fill: list pieces at by: ClerkWeighsParcel" + late,
       "  no fact can fill: list pieces at lines.*.within: ParcelContainsPiece" + late])

    def test_a_thing_that_lacks_a_fact(self):
        """The census names each thing without a fact that it must have, but for a fact that a rule may conclude and a
        thing whose facts may be unknown. A role that a function gives and no fact type has lacks its fact type."""
        root = CENSUS.parent.parent.resolve() / ("lack-" + os.urandom(12).hex())
        self.addCleanup(shutil.rmtree, root)
        root.mkdir()
        (root / "package.json").write_text("{}", encoding="utf-8")
        (root / "coins.md").write_text("Coin(.Name) is an entity type.\nMint(.Name) is an entity type.\nWeight is a value type.\n"
                                       "Coin has Weight.\n  Each Coin has exactly one Weight.\nCoin is from Mint.\nCoin is counted. *\n"
                                       "  Each Coin is counted.\n* Coin is counted iff that Coin has some Weight.\n"
                                       "Coin 'c1' has Weight '3'.\nCoin 'c1' is from Mint 'm1'.\nCoin 'c2' is from Mint 'm1'.\n"
                                       "Medal(.Name) is an entity type.\nMedal has Weight.\n  Each Medal has exactly one Weight.\n"
                                       "Medal is from Mint.\nMedal 'd1' is from Mint 'm1'.\n"
                                       "Object Type 'Medal' is declared open-world.\n"
                                       "Federation 'scales' has URL 'http://127.0.0.1:1'.\nFunction 'weigh' is backed by Federation 'scales'.\n"
                                       "Function 'weigh' yields Role 'CoinHasWeight.2' from JSON Path 'w'.\n"
                                       "Function 'weigh' yields Role 'CoinHasHue.2' from JSON Path 'h'.\n",
                                       encoding="utf-8")
        read = subprocess.run([CENSUS, root], cwd=root, capture_output=True, encoding="utf-8", timeout=120,
                              env=dict(os.environ, CENSUS_METAMODEL=str(ROOT / "metamodel")))
        self.assertEqual(read.returncode, 0)
        self.assertIn("  lacks a mandatory fact: CoinHasWeight says nothing of [c2]\n", read.stdout)
        self.assertIn("  lacks a mandatory fact: FactTypeHasRole says nothing of [CoinHasHue.2]\n", read.stdout)
        self.assertNotIn("Medal", "".join(l for l in read.stdout.splitlines() if "lacks a mandatory fact" in l))
        self.assertIn("its lack is only unknown: 1, of 1 object types\n", read.stdout)

    @unittest.skipUnless(HOST == "java", "The router serves an app with the Java host.")
    def test_a_rule_gives_what_only_a_read_gave(self):
        """What a read left of a fact type that rules give now is left behind, and the facts it now yields say it again."""
        self.root, self.host = CENSUS.parent.parent.resolve() / ("again-" + os.urandom(12).hex()), None
        server = HTTPServer(("127.0.0.1", 0), Depot)
        server.calls, server.keys, server.credentials = [], [], []
        server.trays = [{"id": "s1", "size": "BIG", "at": "A1"}, {"id": "s2", "size": "small", "at": "A2"}]
        self.addCleanup(server.server_close)
        threading.Thread(target=server.serve_forever, daemon=True).start()
        self.addCleanup(server.shutdown)
        package, self.store = self.root / "package", self.root / "compiled"
        package.mkdir(parents=True)
        self.addCleanup(shutil.rmtree, self.root)
        self.addCleanup(self.stop_host)
        (package / "package.json").write_text("{}", encoding="utf-8")
        yields = lambda reading, key, path: "".join(
            f"Function 'list sacks' yields Role '{key}.{i}' from JSON Path '{at}'.\n"
            for i, at in ((1, "id"), (2, path)))
        base = ("Domain 'mill' has Description 'What a mill has weighed.'.\n\nSack(.Name) is an entity type.\nShelf is a value type.\n"
                "Size(.Name) is an entity type.\nSize Word is a value type.\nSack is stacked.\nSack is independent.\nSize is independent.\n"
                "Sack stands at Shelf. *\n  Each Sack stands at at most one Shelf.\n"
                "Federation 'scales' has URL 'SERVER'.\nDomain 'mill' connects to Federation 'scales'.\n"
                "DomainConnectsToFederation 'mill.scales' has Send Mode 'live'.\n"
                "Source 'sack list' has URL 'SERVER/trays'.\nSource 'sack list' uses Connector 'list sacks'.\n"
                "Connector 'list sacks' translates with Translator 'json'.\nFunction 'list sacks' is backed by Federation 'scales'.\n"
                "Function 'list sacks' has callback URI '/trays'.\nFunction 'list sacks' is called with HTTP Method 'GET'.\n"
                + yields("Sack stands at Shelf", "SackStandsAtShelf", "at")).replace("SERVER", f"http://127.0.0.1:{server.server_port}")
        held = "Sack is of Size. *\n  Each Sack is of at most one Size.\n"
        read = base + held + yields("Sack is of Size", "SackIsOfSize", "size")
        ruled = (base + held + "Size is written as Size Word.\n  Each Size is written as at most one Size Word.\n"
                 "Sack is marked with Size Word. *\n  Each Sack is marked with at most one Size Word.\n"
                 "* Sack is of Size iff that Sack is marked with some Size Word and that Size is written as that Size Word.\n"
                 "Size 'Large' is written as Size Word 'big'.\n"
                 + yields("Sack is marked with Size Word", "SackIsMarkedWithSizeWord", "size|lower"))
        keys = ("SYSTEMROOT", "PATH", "TMP", "TEMP", "WINDIR", "JAVA_HOME")
        self.env = {k: os.environ[k] for k in keys if k in os.environ}
        self.env.update(AREST_BASE=str(ROOT / "lambda/base"), CENSUS_METAMODEL=str(ROOT / "metamodel"),
                        AREST_CENSUS=str(CENSUS.with_suffix(".exe") if os.name == "nt" else CENSUS), AREST_LOGIN="miller")

        def compiled(model):
            (package / "mill.md").write_text(model, encoding="utf-8")
            built = subprocess.run([*JAVA, "Compile", package, self.store], cwd=self.root, env=self.env, timeout=180,
                                   capture_output=True, encoding="utf-8", errors="replace")
            self.assertEqual(built.returncode, 0, built.stderr[-1800:] + built.stdout[-500:])
            return built.stdout
        facts = lambda: [sorted(self.call("query", name)) for name in ("SackIsOfSize", "SackStandsAtShelf", "SackIsStacked")]
        compiled(read)
        self.assertEqual(self.call("assert", [["SackIsStacked", "s1"]])[0], "committed")
        page = self.call("sync", "sack list")[0][0][2]
        self.assertEqual(page[0], "committed", page)
        stands = [["s1", "A1"], ["s2", "A2"]]
        self.assertEqual(facts(), [[["s1", "BIG"], ["s2", "small"]], stands, [["s1"]]])
        self.stop_host()
        self.assertIn("what was read is left behind: SackIsOfSize\n", compiled(ruled))
        self.assertEqual(facts(), [[], stands, [["s1"]]])
        page = self.call("sync", "sack list")[0][0][2]
        self.assertEqual(page[0], "committed", page)
        self.assertEqual(facts(), [[["s1", "Large"]], stands, [["s1"]]])

    def test_a_cell_of_an_app(self):
        """A cell of an app's store holds a store of its own, which a call names beside its app, and a cell of that one
        after a slash. Each starts with the app's readings, and none names what another holds."""
        self.root, self.host = CENSUS.parent.parent.resolve() / ("celled-" + os.urandom(12).hex()), None
        self.addCleanup(shutil.rmtree, self.root)
        for folder in "registry", "package":
            (self.root / folder).mkdir(parents=True)
            (self.root / folder / "package.json").write_text("{}", encoding="utf-8")
        (self.root / "registry/apps.md").write_text(
            "App(.id) is an entity type.\nPackage Directory is a value type.\nStore Directory is a value type.\n"
            "App has Package Directory.\n  Each App has exactly one Package Directory.\n"
            "App has Store Directory.\n  Each App has exactly one Store Directory.\n\n"
            "App 'mill' has Package Directory 'package'.\nApp 'mill' has Store Directory 'store'.\n", encoding="utf-8")
        (self.root / "package/mill.md").write_text(
            "Domain 'mill' has Description 'What a mill has weighed.'.\n\nSack(.Name) is an entity type.\nSack is filled.\n"
            "Flour Sack is a subtype of Sack.\n", encoding="utf-8")
        keys = ("SYSTEMROOT", "PATH", "TMP", "TEMP", "WINDIR", "JAVA_HOME")
        env = {k: os.environ[k] for k in keys if k in os.environ}
        env.update(AREST_BASE=str(ROOT / "lambda/base"), CENSUS_METAMODEL=str(ROOT / "metamodel"),
                   AREST_CENSUS=str(CENSUS.with_suffix(".exe") if os.name == "nt" else CENSUS),
                   AREST_REGISTRY="registry", AREST_REGISTRY_STORE="apps", AREST_LOGIN="miller")

        def router():
            return subprocess.Popen([*JAVA, "Router"], cwd=self.root, env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                    stderr=subprocess.DEVNULL, encoding="utf-8", errors="replace")
        self.host = router()
        self.timeout = threading.Timer(400, self.host.kill)
        self.timeout.start()
        self.addCleanup(self.stop_host)

        def ask(tool, *args, **place):
            result = self.rpc("tools/call", {"name": tool, "arguments": {"app": "mill", "args": args, **place}})
            return result["isError"], result["content"][0]["text"]

        def sacks(**place):
            failed, rows = ask("query", "SackIsFilled", **place)
            self.assertFalse(failed, rows)
            return sorted(name for name, in json.loads(rows))
        self.assertFalse(ask("apps_compile")[0])
        self.assertEqual(ask("query", "SackIsFilled", cell="north"), (True, '["no cell is named","mill/north"]'))
        for place, name, inside in ({}, "north", "mill"), ({}, "south", "mill"), ({"cell": "north"}, "Lyon", "north"):
            self.assertIn('"committed"', ask("assert", [["DomainIsContainedInDomain", name, inside]], **place)[1])
        for cell, sack in ("north", "s1"), ("south", "s2"), ("north/Lyon", "s3"):
            self.assertIn('"committed"', ask("assert", [["SackIsFilled", sack]], cell=cell)[1])
        self.assertEqual([sacks(), sacks(cell="north"), sacks(cell="south"), sacks(cell="north/Lyon")],
                         [[], ["s1"], ["s2"], ["s3"]])
        # a fact may be said in the words of the readings, beside others or alone, and taken back in them
        for args in ["Sack 's4' is filled."], [["Sack 's5' is filled", ["SackIsFilled", "s6"]]]:
            self.assertIn('"committed"', ask("assert", *args, cell="south")[1])
        self.assertEqual(sacks(cell="south"), ["s2", "s4", "s5", "s6"])
        self.assertIn('"committed"', ask("retract", "Sack 's4' is filled.", "Sack 's5' is filled.", "Sack 's6' is filled.", cell="south")[1])
        self.assertEqual(sacks(cell="south"), ["s2"])
        self.assertEqual(ask("assert", "Sack 's4' is empty."), (True, "no fact type reads “Sack 's4' is empty”"))
        # one that names its player by a subtype says too that it is one of them, and it stays one when that is taken back
        self.assertIn('"committed"', ask("assert", "Flour Sack 's7' is filled.", cell="south")[1])
        self.assertEqual(sacks(cell="south"), ["s2", "s7"])
        self.assertEqual(ask("query", "what Flour Sack is filled?", cell="south"), (False, '[["s7"]]'))
        self.assertIn('"committed"', ask("retract", "Flour Sack 's7' is filled.", cell="south")[1])
        self.assertEqual(sacks(cell="south"), ["s2"])
        self.assertIn(["s7", "Flour Sack"], json.loads(ask("query", "ObjectTypeInstanceIsInstanceOfObjectType", cell="south")[1]))
        self.assertTrue(ask("query", "SackIsFilled", cell="south/Lyon")[0])
        self.assertTrue(ask("query", "SackIsFilled", cell="../north")[0])
        # a cell has the program of its app, so the app alone is compiled, and each cell is changed with it
        self.assertEqual(ask("apps_compile", cell="north")[0], True)
        with open(self.root / "package/mill.md", "a", encoding="utf-8") as readings:
            readings.write("Sack is sold.\n")
        self.assertFalse(ask("apps_compile")[0])
        for place in {}, {"cell": "north"}, {"cell": "north/Lyon"}:
            self.assertIn('"committed"', ask("assert", [["SackIsSold", "s9"]], **place)[1])
        self.assertEqual(sacks(cell="north/Lyon"), ["s3"])
        # one that refuses what it holds under the new readings keeps them from all
        self.assertIn('"committed"', ask("assert", [["SackIsSold", "s1"]], cell="north")[1])
        with open(self.root / "package/mill.md", "a", encoding="utf-8") as readings:
            readings.write("Sack is weighed.\nIt is impossible that some Sack is filled and that Sack is sold.\n")
        failed, why = ask("apps_compile")
        self.assertTrue(failed)
        self.assertIn("north: ", why)
        for place in {}, {"cell": "north"}, {"cell": "south"}:
            self.assertIn("fits no fact type", ask("assert", [["SackIsWeighed", "s1"]], **place)[1])
        self.assertEqual([sacks(cell="north"), sacks(cell="south")], [["s1"], ["s2"]])
        # a compile that another router runs takes the stores from the one that serves them, which then serves what it left
        readings = self.root / "package/mill.md"
        readings.write_text(readings.read_text(encoding="utf-8").replace("It is impossible that", "### It is impossible that"), encoding="utf-8")
        mine, self.host = self.host, router()
        try:
            failed, why = ask("apps_compile")
            self.host.communicate(timeout=60)
        finally:
            self.host.kill()
            self.host = mine
        self.assertFalse(failed, why)
        for place in {}, {"cell": "north"}, {"cell": "south"}:
            self.assertIn('"committed"', ask("assert", [["SackIsWeighed", "s1"]], **place)[1])

    def test_a_routed_app_opens_its_credential(self):
        # The router compiles the app and serves it, each in a process of its own, and only the app's package has the key.
        self.root, self.host = CENSUS.parent.parent.resolve() / ("routed-" + os.urandom(12).hex()), None
        server = HTTPServer(("127.0.0.1", 0), Depot)
        server.calls, server.keys, server.codes, server.credentials, server.code = [], [], [], [], 201
        self.addCleanup(server.server_close)
        threading.Thread(target=server.serve_forever, daemon=True).start()
        self.addCleanup(server.shutdown)
        registry, package, vault = self.root / "registry", self.root / "package", self.root / "vault"
        self.addCleanup(shutil.rmtree, self.root)
        for folder in registry, package, vault:
            folder.mkdir(parents=True)
            (folder / "package.json").write_text("{}", encoding="utf-8")
        (registry / "apps.md").write_text(
            "App(.id) is an entity type.\nPackage Directory is a value type.\nStore Directory is a value type.\n"
            "App has Package Directory.\n  Each App has exactly one Package Directory.\n"
            "App has Store Directory.\n  Each App has exactly one Store Directory.\n\n"
            "App 'mill' has Package Directory 'package'.\nApp 'mill' has Store Directory 'store'.\n"
            "App 'vault' has Package Directory 'vault'.\nApp 'vault' has Store Directory 'kept'.\n", encoding="utf-8")
        (vault / "vault.md").write_text(
            "Domain 'vault' has Description 'What only its keepers see.'.\n\nCoin(.Name) is an entity type.\nCoin is counted.\n"
            "Access Role 'keeper' is authorized for Permission 'read' on Function 'Coin'.\n"
            "Access Role 'keeper' is authorized for Permission 'list' on Function 'Coin'.\n"
            "Access Role 'keeper' is authorized for Permission 'create' on Function 'CoinIsCounted'.\n"
            "User 'u-7' has Access Role 'keeper'.\nUser 'u-7' is authenticated.\n"
            "User 'u-8' has Access Role 'keeper'.\nUser 'u-8' is authenticated.\n", encoding="utf-8")
        (package / "mill.md").write_text(
            "Domain 'mill' has Description 'What a mill has weighed.'.\n\nSack(.Name) is an entity type.\nSack is filled.\nSack is stacked.\n"
            "State Machine Definition 'sack' is for Object Type 'Sack'.\n"
            "Status 'empty' is initial in State Machine Definition 'sack'.\n"
            "Transition 'fill' is defined in State Machine Definition 'sack'.\n"
            "Transition 'fill' is from Status 'empty'.\nTransition 'fill' is to Status 'full'.\n"
            "Transition 'fill' is triggered by Event Type 'Sack is filled'.\n"
            "Predicate 'weigh sack' is performed during Transition 'fill'.\n"
            "Function 'weigh sack' is backed by Federation 'scales'.\nFunction 'weigh sack' has callback URI '/weigh'.\n"
            "Function 'weigh sack' is called with HTTP Method 'POST'.\n"
            f"Federation 'scales' has URL 'http://127.0.0.1:{server.server_port}'.\n"
            "Federation 'scales' authenticates with Header 'Authorization'.\nDomain 'mill' connects to Federation 'scales'.\n"
            "DomainConnectsToFederation 'mill.scales' has Send Mode 'live'.\n", encoding="utf-8")
        token = "'the scales'' {token}'"
        (package / ".env").write_text(
            f"AREST_MASTER_KEY={os.urandom(32).hex()}\nDomainConnectsToFederation 'mill.scales' carries Secret Reference "
            f"'{token.replace(chr(39), chr(39) * 2)}'.\n", encoding="utf-8")
        keys = ("SYSTEMROOT", "PATH", "TMP", "TEMP", "WINDIR", "JAVA_HOME")
        env = {k: os.environ[k] for k in keys if k in os.environ}
        env.update(AREST_BASE=str(ROOT / "lambda/base"), CENSUS_METAMODEL=str(ROOT / "metamodel"),
                   AREST_CENSUS=str(CENSUS.with_suffix(".exe") if os.name == "nt" else CENSUS),
                   AREST_REGISTRY="registry", AREST_REGISTRY_STORE="apps", AREST_LOGIN="miller")
        self.addCleanup(self.stop_host)

        def serve(*program):
            self.host = subprocess.Popen([*JAVA, *program], cwd=self.root, env=env, stdin=subprocess.PIPE,
                                         stdout=subprocess.PIPE, stderr=subprocess.PIPE, encoding="utf-8", errors="replace")
            self.timeout = threading.Timer(300, self.host.kill)
            self.timeout.start()
        serve("Router")
        # What a router lists is what any app it serves can answer: a client can only call a tool that is listed, and the
        # registry itself reads no Source.
        self.assertIn("sync", [tool["name"] for tool in self.rpc("tools/list", {})["tools"]])

        def ask(tool, **arguments):
            result = self.rpc("tools/call", {"name": tool, "arguments": {"app": "mill", **arguments}})
            self.assertFalse(result["isError"], result)
            return result["content"][0]["text"]
        said = [ask("apps_compile"), ask("assert", args=[[["SackIsFilled", "s1"]]]), ask("facts", args=[])]
        [entry] = json.loads(said[1])[-1][1]
        self.assertEqual(entry[:4], ["weigh sack", "s1", "sent", "201"])
        self.assertEqual([call[:2] for call in server.calls], [("POST", "/weigh")])
        self.assertEqual(server.credentials, [token])
        self.assertNotIn(token, "".join(said))
        # An answer that is longer than a call carries still says what became of the write.
        name = "s" * 2000100
        for tool, arguments, counts in (("assert", [[["SackIsStacked", name]]], (True, False)), ("retract", [{"Sack": name}], (False, True))):
            [outcome, [_, added], [_, back], [why, *_]] = json.loads(ask(tool, args=arguments))
            self.assertEqual((outcome, added > 0, back > 0), ("committed", *counts))
            self.assertEqual(why, "the answer is longer than a call carries")
        self.stop_host()
        # A login may be a credential that a provider vouches for. While it names no one, each answer of a verb has a
        # second text that says so in the words of the readings, and none once the provider names a user.
        address = f"http://127.0.0.1:{server.server_port}/me"
        env.update(AREST_LOGIN="users API-Key k-7", AREST_LOGIN_URL=address)
        for program in ("Router",), ("Host", self.root / "store"):
            with self.subTest(program[0]):
                server.person = None
                serve(*program)
                asked = {"name": "query", "arguments": {"app": "mill", "args": ["SackIsFilled"]}}
                rows, why = self.rpc("tools/call", asked)["content"]
                self.assertEqual(json.loads(rows["text"]), [["s1"]])
                says, *where = json.loads(why["text"])
                self.assertIn("anonymous caller", says)
                self.assertEqual(where, [["asked", address], ["answered", "503"]])
                server.person = "u-7"
                self.assertEqual(len(self.rpc("tools/call", asked)["content"]), 1)
                self.assertEqual(server.credentials[-1], "users API-Key k-7")
                self.stop_host()
        # A browser signs in by the session the provider keeps for it: the HTTP listener sends the cookie of the name
        # it is given to the provider, and no other cookie, and a request without that cookie is asked of no one.
        with closing(socket.socket()) as probe:
            probe.bind(("127.0.0.1", 0))
            port = probe.getsockname()[1]
        env.update(AREST_HTTP_PORT=str(port), AREST_LOGIN_COOKIE="sid")
        server.sessions, server.cookies = {"sid=abc": "u-9"}, []
        serve("Router")
        self.rpc("tools/call", asked)

        def page(cookie):
            browser = HTTPConnection("127.0.0.1", port, timeout=120)
            self.addCleanup(browser.close)
            browser.request("GET", "/mill/", headers={"Accept": "application/json", **({"Cookie": cookie} if cookie else {})})
            return browser.getresponse().status
        self.assertEqual((page(None), page("other=1"), server.cookies), (200, 200, []))
        self.assertEqual((page("other=1; sid=abc; more=2"), server.cookies), (200, ["sid=abc"]))
        self.assertEqual((page("sid=abc"), server.cookies), (200, ["sid=abc"]))
        # A person signs in on the page with a key of their own, which the provider is asked about once. A request that
        # did not sign in is nobody's: it is shown nothing of what the server's login may see, and does not write.
        def visit(method, path, body=None, **headers):
            browser = HTTPConnection("127.0.0.1", port, timeout=120)
            self.addCleanup(browser.close)
            browser.request(method, path, None if body is None else json.dumps(body),
                            {"Accept": "application/json", "Content-Type": "application/json", **headers})
            answer = browser.getresponse()
            return answer.status, json.loads(answer.read()), answer.getheader("Set-Cookie") or ""
        stack = {"name": "assert", "arguments": {"app": "mill", "args": [[["SackIsStacked", "s2"]]]}}
        self.assertFalse(self.rpc("tools/call", stack)["isError"])
        [fill] = map(dict, dict(json.loads(ask("resource", args=[["Sack", "s2"]])))["actions"])
        write = [*fill["submit"][1:], []]
        self.assertEqual(visit("POST", "/mill/submit", write)[0], 401)
        ask("apps_compile", app="vault")
        counted = json.loads(ask("assert", app="vault", args=[[["CoinIsCounted", "c1"]]]))
        self.assertEqual(counted[0], "committed", counted)

        def coins(**headers):
            """What a page of the vault shows of its coins: the way to them, their list and one of them."""
            asked = [visit("GET", path, **headers)[1] for path in ("/vault/", "/vault/Coin", "/vault/Coin/c1")]
            frame = [[], ["Coin"], [["master", 400]], ["render:listview", "render:button"], [], []]
            return ["Coin" in dict(asked[0]["links"]), *("c1" in json.dumps([page.get(part) for part in ("links", "facts", "items")])
                                                        for page in asked[1:]), "c1" in json.dumps(visit("POST", "/vault/navigate", frame, **headers)[1])]
        self.assertEqual(coins(), [False] * 4)
        self.assertEqual(visit("POST", "/mcp", {"jsonrpc": "2.0", "id": 1, "method": "tools/list"})[0], 401)
        self.assertEqual({k: visit("GET", "/session")[1][k] for k in ("signIn", "user")}, {"signIn": True, "user": ""})
        mine = {"key": "k-8"}
        self.assertEqual(visit("POST", "/session", mine, Origin="https://other.example")[0], 403)
        self.assertEqual(visit("POST", "/session", mine, **{"Content-Type": "text/plain"})[0], 415)
        server.person = None
        self.assertEqual(visit("POST", "/session", mine)[::2], (401, ""))
        server.person = "u-8"
        status, who, cookie = visit("POST", "/session", mine)
        self.assertEqual((status, who["user"], server.credentials[-1]), (200, "u-8", "users API-Key k-8"))
        self.assertTrue(cookie.endswith("; Path=/; HttpOnly; SameSite=Strict; Max-Age=28800"), cookie)
        signed, asks = {"Cookie": cookie.split(";")[0]}, server.credentials.count("users API-Key k-8")
        self.assertEqual(visit("GET", "/session", **signed)[1]["user"], "u-8")
        # Java's own client, the Swing window's, sends the same cookie back with its value in quotes.
        name, _, value = signed["Cookie"].partition("=")
        self.assertEqual(visit("GET", "/session", Cookie=f'$Version="1"; {name}="{value}";$Path="/"')[1]["user"], "u-8")
        self.assertEqual(visit("GET", "/session", **signed, Origin="https://other.example")[0], 403)
        self.assertEqual(coins(**signed), [True] * 4)
        self.assertEqual(visit("POST", "/mill/submit", write, **signed)[1]["outcome"], "committed")
        self.assertEqual(server.credentials.count("users API-Key k-8"), asks)
        self.assertIn("Max-Age=0", visit("POST", "/session", {"key": ""}, **signed)[2])
        self.assertEqual(coins(**signed), [False] * 4)
        self.assertEqual(visit("GET", "/session", **signed)[1]["user"], "")
        self.assertEqual(visit("POST", "/mill/submit", write, **signed)[0], 401)
        # Each client starts a router of its own with the same settings. A second one serves its client without the port,
        # and has the port once the first one is gone.
        first = self.host, self.timeout
        self.addCleanup(first[0].kill)
        serve("Router")
        self.assertIn("sync", [tool["name"] for tool in self.rpc("tools/list", {})["tools"]])
        second = self.host, self.timeout
        self.host, self.timeout = first
        self.stop_host()
        self.host, self.timeout = second
        for _ in range(120):
            try:
                answer = visit("GET", "/session")[0]
                break
            except ConnectionError:
                answer = None
                time.sleep(0.5)
        self.assertEqual(answer, 200)
        self.stop_host()
        # A shared server is reached by the host it is published under, and there no request is the server's login. A
        # client speaks MCP to it by POST, signed in by its own credential; a verb is passed on only for a caller the
        # app's facts hold as authenticated, and compiling stays at the server's own connection.
        env.update(AREST_HTTP_HOST="mill.example")
        serve("Router")
        self.rpc("tools/call", asked)

        def post(message, host="mill.example", **headers):
            client = HTTPConnection("127.0.0.1", port, timeout=120)
            self.addCleanup(client.close)
            client.request("POST", "/mcp", json.dumps({"jsonrpc": "2.0", **message}),
                           {"Host": host, "Content-Type": "application/json", **headers})
            answer = client.getresponse()
            return answer.status, answer.read().decode("utf-8")
        # The cookie of a published host is that host's alone, and goes over TLS only.
        cookie = visit("POST", "/session", mine, Host="mill.example")[2]
        self.assertTrue(cookie.startswith("__Host-arest-session=") and cookie.endswith("; Secure"), cookie)
        key = {"Authorization": "users API-Key k-7"}
        call = {"id": 1, "method": "tools/call", "params": asked}
        self.assertEqual([post(call)[0], post(call, host=f"127.0.0.1:{port}", **key)[0]], [401, 403])
        self.assertEqual(post({"method": "notifications/initialized"}, **key), (202, ""))
        status, told = post({"id": 2, "method": "tools/list"}, **key)
        self.assertEqual(status, 200)
        self.assertIn("query", [tool["name"] for tool in json.loads(told)["result"]["tools"]])
        for name in "query", "apps_compile":
            status, told = post({"id": 3, "method": "tools/call", "params": {**asked, "name": name}}, **key)
            self.assertEqual((status, json.loads(told)["result"]["isError"]), (200, True), told)
            self.assertNotIn("s1", told)
        self.stop_host()


if __name__ == "__main__":
    unittest.main(verbosity=2)
