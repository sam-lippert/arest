"""Locate the audited declarations and check fixed host keys for drift.

Run after building readings-census. Lean performs the semantic checks. This
tool supplements them with source locations and a literal-use regression.
"""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import uuid


HOST = Path(__file__).resolve().parent
METAMODEL = HOST.parent.parent / "metamodel"
DEFINITION = re.compile(r"[*+]+ Each (.+?) is an? (.+?) that ")
OBJECTIFICATION = re.compile(r'(.+?) objectifies "(.+)"\.')
TYPE = re.compile(r"[A-Z]\w*(?: [A-Z]\w*)*")


def declarations(folder):
    """Index the actual one-line declarations, preserving the source text."""
    result = {}
    for path in sorted(folder.glob("*.md")):
        text = path.read_text(encoding="utf-8-sig")
        visible = re.sub(r"<!--.*?-->", lambda m: "\n" * m[0].count("\n"), text, flags=re.S)
        fenced = False
        for line, original in enumerate(visible.splitlines(), 1):
            if original.lstrip().startswith("```"):
                fenced = not fenced
                continue
            if fenced or not original.strip() or original.lstrip().startswith("#"):
                continue
            said = original.strip()
            for r in said.strip(" .+*\t").split(" / "):
                result.setdefault(r, []).append((path.name, line, said))
            # The first definition of a subtype declares the fact type of its members, an acyclic ring constraint
            # the one of the pairs its facts lead between, and an objectification its links to the players of its roles.
            if defined := DEFINITION.match(said):
                result.setdefault(f"{defined[2]} is {defined[1]}", [(path.name, line, said)])
            elif said.endswith(" is acyclic."):
                result.setdefault(f"{said.removesuffix(' is acyclic.')} via traversals", [(path.name, line, said)])
            elif nested := OBJECTIFICATION.fullmatch(said):
                for player in TYPE.findall(nested[2]):
                    result.setdefault(f"{nested[1]} involves {player}", [(path.name, line, said)])
                    result.setdefault(f"{player} is involved in {nested[1]}", [(path.name, line, said)])
    return result


def literals():
    """Track plain Lean string literals, excluding nested and line comments."""
    files = sorted((HOST / "LambdaHost").rglob("*.lean")) + [HOST / "Census.lean"]
    tokens = re.compile(r'/-|-/|--|"(?:[^"\\]|\\.)*"')
    for path in files:
        # The requirements cannot witness their own use.
        if path.stem == "DomainKeys" or path.stem.endswith("Tests"):
            continue
        depth = 0
        for n, line in enumerate(path.read_text(encoding="utf-8-sig").splitlines(), 1):
            for match in tokens.finditer(line):
                s = match[0]
                if s == "/-":
                    depth += 1
                elif depth:
                    depth -= int(s == "-/")
                elif s == "--":
                    break
                elif s.startswith('"'):
                    yield s[1:-1], f"{path.relative_to(HOST).as_posix()}:{n}"


def attach(rows, metamodel, references):
    declared = {row["key"] for row in rows if not row["subtype"]}
    expected = {row["key"] for row in rows if row["required"]}
    indexed = declarations(metamodel)
    seen = {}
    for key, location in references:
        if key in declared:
            seen.setdefault(key, []).append(location)
    if seen.keys() != expected:
        raise ValueError(f"Host relations missing from the contract {sorted(seen.keys() - expected)}. "
                         f"Unused contract entries {sorted(expected - seen.keys())}.")
    for row in rows:
        if row["subtype"]:
            continue
        spelling = row["reading"].replace(" - ", "- ")
        hits = indexed.get(spelling, [])
        if len(hits) != 1:
            raise ValueError(f"Inspect the {len(hits)} source matches for {spelling!r}")
        file, line, source = hits[0]
        row.update(file=file, line=line, source=source, uses=seen.get(row["key"], []))
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="Destination relations.json")
    args = parser.parse_args()
    tool = HOST / ".lake/build/bin" / ("readings-census.exe" if os.name == "nt" else "readings-census")
    dest = HOST / ".lake/build" / f"relations-{uuid.uuid4().hex}.json"
    try:
        env = dict(os.environ, CENSUS_MEANINGS=str(dest))
        subprocess.run([tool, "--meanings", METAMODEL], env=env, cwd=HOST, check=True)
        rows = attach(json.loads(dest.read_text(encoding="utf-8")), METAMODEL, literals())
    finally:
        dest.unlink(missing_ok=True)
    args.output.write_text(json.dumps(rows, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"{sum('source' in r for r in rows)} primary and alternate source locations verified")


if __name__ == "__main__":
    main()

