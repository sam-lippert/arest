# Federation

Some facts live elsewhere: customers in a CRM, payments at a payment service. The readings can say where such facts are, how to read them, and which call to make when something happens here. The host only sends the requests that the readings describe.

What arrives becomes facts of the store. It is judged like any other write, and it can trigger transitions and rules.

## The service and the connection

A federation is a service with its address and headers. The app's domain connects to it.

```forml2
Domain 'orders' connects to Federation 'crm'.
Federation 'crm' has URL 'https://crm.example.com/api'.
Federation 'crm' authenticates with Header 'Authorization'.
Federation 'crm' has Prefix 'Bearer '.
Federation 'crm' has Header 'Accept' with Header Value 'application/json'.
```

The connection has a name, the domain and the federation joined by a dot. Its send mode says what happens to a request:

```forml2
DomainConnectsToFederation 'orders.crm' has Send Mode 'dry'.
```

| Send mode | Effect |
| --- | --- |
| none | Nothing is sent. |
| `dry` | The request is worked out but not sent. The answer to the write shows it, except from `submit`, which answers the updated resource. |
| `live` | The request is sent. |

Begin with `dry`, look at the requests, and then change it.

Where several domains connect to one federation, a call uses the connection of the domain its Function belongs to. Where only one domain connects to it, every call to that federation uses that connection, also the read of an object type that a library's readings declare.

## Credentials

A credential never stands in the readings. Put its sentence in a `.env` file in the package, which stays out of the repository:

```forml2
DomainConnectsToFederation 'orders.crm' carries Secret Reference '<the token>'.
```

Write an apostrophe in the token twice, as in any quoted value. The compile seals the value with the key in `AREST_MASTER_KEY` and stores only the sealed form. The host opens it with the same key at the moment it sends a request. A host without the key can't use the credential.

A credential that you give to a verb, such as `assert`, is sealed in the same way before anything else is done with it. No answer shows it as you gave it. The metamodel says which object types are stored so, and you can say it of your own:

```forml2
Object Type 'Secret Reference' is stored through Function 'crypt:encrypt'.
```

Keep the app's key in the `.env` of its own package, as the line `AREST_MASTER_KEY=<the key>`. The compile and the host look there first, then in their environment, and last in the `.env` of the `arest` checkout. An app that seals nothing needs no key.

The URL is used as written, also where it leads into your own network. `validate` warns of one that names `localhost` or writes an address there, however the address is written. It looks no other name up, so only name services you trust.

## An object type that lives elsewhere

If a type's instances are the documents of a service, say which field states which fact:

```forml2
Client(.id) is an entity type.
Client has Email Address.
  Each Client has at most one Email Address.
Client has Plan Name.
  Each Client has at most one Plan Name.
Client is active.

Federation 'crm' speaks REST Dialect 'payload'.
Object Type 'Client' is backed by Federation 'crm'.
Object Type 'Client' has URI '/clients'.
Object Type 'Client' is identified at JSON Path 'id'.
Fact Type 'Client has Email Address' is federated at JSON Path 'email|lower'.
Fact Type 'Client has Plan Name' is federated at JSON Path 'plan'.
Fact Type 'Client is active' is federated at JSON Path 'active'.
```

`sync` with `["Client"]` reads the documents, and with `[["Client", {"id": "c1"}]]` one of them.

The dialect says how the service names a document. With `payload`, the REST interface of Payload CMS, changing a federated fact here also updates the document there. With `path`, a document is at `/clients/<id>` and is only read, one at a time.

### Reading another AREST app

With `arest`, the service is another AREST app. The two apps share the readings, so no field needs a path:

```forml2
Issue(.id) is an entity type.
Issue has Title. *
  Each Issue has at most one Title.

Federation 'planning' has URL 'https://planning.example.com'.
Federation 'planning' speaks REST Dialect 'arest'.
Object Type 'Issue' is backed by Federation 'planning'.
```

`sync` with `[["Issue", {"id": "42"}]]` reads that app's page of the issue, `/Issue/42`, and takes each fact by the name of its fact type. A fact type of the object type is read if it has a mark and no rule of this app gives it. One without a mark is this app's own. A page holds the facts of the thing's own row, those of one or two roles with the thing in the first and one value for it. It is only read: a fact is changed in the app that holds it.

That app answers what its readings let its caller read. On the same machine, the caller is the login that serves it. On another, it is the User whom the federation's Secret Reference names.

A filter after the bar changes a value as it is read, such as `lower`, `upper`, `iso` or `date`. `iso` reads a time, in seconds since 1970 or written in UTC, and gives no value for a time at another offset. A field that is read through a filter is written only if the readings name the filter that undoes it: `Fact Type 'Client has Plan Name' is written through Filter 'upper'.`

## A list that is read

A source is anything else that answers with rows. Its connector says how to ask and what each row states:

```forml2
Source 'payments' has URL 'https://pay.example.com/v1/payments'.
Source 'payments' uses Connector 'read payments'.
Connector 'read payments' fetches with Fetcher 'fetch'.
Connector 'read payments' translates with Translator 'json'.
Function 'read payments' is backed by Federation 'pay'.
Function 'read payments' has callback URI '/payments'.
Function 'read payments' is called with HTTP Method 'GET'.
Function 'read payments' has Query Parameter 'limit' with Parameter Value '100'.
Function 'read payments' reads rows at JSON Path '$.data'.
Function 'read payments' reads rows where JSON Path '$.status' equals Condition Value 'paid'.
Function 'read payments' yields Role 'OrderIsPaid.1' from JSON Path '$.order'.
Function 'read payments' pages while JSON Path '$.has_more'.
Function 'read payments' pages by Query Parameter 'starting_after'.
Function 'read payments' pages from JSON Path '$.data[-1].id'.
```

`sync` with `["payments"]` reads it. Each page is one write. A role is named by its fact type and position.

`Source 'payments' is read while Fact Type 'Order awaits payment' holds.` keeps it from being read when nothing needs it.

Say that a source is for an answer alone where its rows are only wanted now and then, and only the service changes them:

```forml2
Source 'payments' is for an answer alone.
```

`sync` then answers the facts that each page states, by fact type, and the store keeps none of them:

```json
["page", "https://pay.example.com/v1/payments?limit=100", ["answered", [["OrderIsPaid", [["o-17"], ["o-18"]]]]], "F", "#"]
```

No constraint judges such facts and no rule sees them. A query parameter takes what the caller gives: with `has Query Parameter 'query' with Parameter Value 'created>={from}'`, the call is `[["payments", {"from": "1788220800"}]]`.

The mark of a fact type says who gives its facts and how they are kept. Without a mark, what is read is added like any other fact, and anyone may enter one too. A fact type that a function yields and no rule derives can carry a mark:

| Mark | What a read does |
| --- | --- |
| `*`, `**` | The facts come from the read alone, and nobody enters them. A page replaces the fact it reads again, by the fact type's uniqueness constraint, and leaves the rest. `retract` takes one back. |
| `+`, `++` | The same, but anyone may enter a fact, on a form too. An entered fact stands, and what is read doesn't replace it. |

```forml2
Order was found in Source. **
Function 'read payments' yields Role 'OrderWasFoundInSource.1' from JSON Path '$.order'.
Function 'read payments' yields Role 'OrderWasFoundInSource.2' from JSON Path '{@source}'.
```

In a path, `{@source}` is the name of the source that is read. `{@path}` is what the caller gave as `path`, and `{path}` in the callback URI is replaced by it: `[["a page", {"path": "/guide"}]]`. Several are read in one call: `[["a page", {"path": "/guide"}], ["a page", {"path": "/prices"}]]`.

An answer can be text, such as a Markdown page. Its rows are at `$`. One row has the whole page at `$.text`. Each line `**Last Updated:** May 1` is a row with `$.key` and `$.value`, and each line `- [Guide](https://example.com/guide): how to start` is a row with `$.title`, `$.url` and `$.description`.

Each answer is recorded as a `Response` with its URL, status code and time. The body isn't kept.

With `Fetcher 'mbox'` the Java host reads a mailbox on its own machine, and needs Python for it. The connection's secret reference is the path of the `INBOX` file. The callback URI names a folder beside it, as `/Sent` does, and `/INBOX` is the file itself. The query parameters `from`, `to` and `id` choose the mail. A row holds the paths `message_id`, `from`, `to` or `cc`, `date`, `subject`, `body`, `own_text` (the body without what it quotes) and `in_reply_to`. A mail to several addresses has a row for each.

## Calling a service

A [predicate performed during a transition](04-state-machines.md#doing-something-on-a-transition) is a call when the readings say how to make it:

```forml2
Predicate 'send receipt' is performed during Transition 'place'.
Function 'send receipt' is backed by Federation 'mail'.
Function 'send receipt' has callback URI '/send'.
Function 'send receipt' is called with HTTP Method 'POST'.
Function 'send receipt' sends Role 'OrderWasPlacedByCustomer.2' to JSON Path 'to'.
Function 'send receipt' fills JSON Path 'subject' with Body Template 'Your order'.
Function 'send receipt' asserts Fact Type 'Order is acknowledged' on success.
Event Type 'Order is acknowledged' can be created by Predicate 'send receipt'.
```

The last sentence is a permission: without it, the answer of a call can't add that fact.

The marks above say how the facts of an answer are kept too. Of a fact type marked `*` or `**`, a later answer replaces what an earlier one or a read gave.

Every value goes out as JSON text, even one that is all digits. Where the service takes a number, or true or false, say so:

```forml2
Function 'send receipt' fills JSON Path 'copies' with Body Number '2'.
Function 'send receipt' fills JSON Path 'archived' with Body Truth Value 'false'.
```

A call that lacks a value isn't sent, and its answer names the JSON path. Only a value that rules alone conclude may be absent: where a derived fact type (`*` or `**`) holds nothing for the order, the field is left out. That goes for a list of such facts too.

A template can also write every fact that a fact type says of the order, one sentence to a line: `{#Order contains Item}`. What a call must be told beside the order itself, such as a price list, is derived as facts about it, and the readings can say that they are for nothing else:

```forml2
Order is quoted with Item at Price. *
* Order is quoted with Item at Price iff that Order contains that Item and that Item has that Price.
Fact Type 'Order is quoted with Item at Price' is for a call alone.
```

The answer of a write and of `get` leaves such facts out. `query` finds them.

A callback URI can name a query parameter in braces, as `/orders/{id}` does. The value then stands in the path, and the query doesn't repeat it.

A fact can make the call too, without a transition:

```forml2
Fact Type 'Customer asks for receipt of Order' is activated by Predicate 'send receipt'.
API 'CustomerAsksForReceiptOfOrder.send receipt' accepts Object Type 'Order' as parameter.
```

A write that newly states such a fact, or whose rules newly conclude one, calls the predicate for the order the fact names. So the answer of one call can make the next in the same write. A fact withdrawn before its call is made takes the call back, unless another fact asks for it too. A fact withdrawn and stated again calls again. What a compile puts in the store calls nothing.

The call is made after the write is committed, and the store holds what is owed until then. A call that got no answer is made again, twice at most, and only if repeating it is harmless: its method is `GET`, `HEAD`, `OPTIONS`, `PUT` or `DELETE`, the readings say that the function is idempotent, or it sends a role to the header `Idempotency-Key`.

If the host stops while a call is out, nobody knows whether the call arrived. A call that is harmless to repeat at any time is still owed then, and the next write makes it. Any other call isn't made again by itself. That includes one with an `Idempotency-Key`, because a service keeps the key only for a while. To make such a call anyway, say that it's owed: `assert [[["PredicateIsOwedForObjectTypeInstance", "send receipt", "o-17"]]]`.

Several hosts can serve one store. Before such a call goes out, its host records in the store that it is made, and only one host can do that. Another host that was about to make the call answers `it is made already`.

A host answers its requests one at a time, in the order they came in. In the Java host a request that waits for a service's answer holds up none of the others: they are answered meanwhile, reads and writes alike.

[metamodel/federation.md](../metamodel/federation.md) and [metamodel/core.md](../metamodel/core.md) declare the rest, such as values sent as query parameters or headers, lists in a body, and rows matched to an entity by another key.

## What isn't known

A fact that wasn't fetched isn't false. The metamodel marks a type that is backed by a service as open-world, and any other type as closed-world unless you say `Object Type 'Client' is declared open-world.`

The constraints and rules see only what the store holds. So a violation they report is real, but they can't find one in what was never read. When a type is open-world, `Each Client has exactly one Region.` refuses a second Region, and it accepts a Client whose Region isn't known yet. If you want to be told what is missing, state it as an obligation: `It is obligatory that each Client has some Region.` A rule with `it is not true that` about such a type also takes a missing fact for a false one. Read what the rule needs first, or have the service state the negative as a fact of its own.

A [count](05-derivation-rules.md#counting-and-adding-up) over such a type is of what is known: there are at least that many, and 0 says that none is known. So a rule that asks for more than 2 holds whatever else is read, and one that asks for 0 or for fewer than 2 may not. An answer to a question that rests on such a number says so: `a number here counts what is known, so there are at least that many`.

Next: [MCP verbs](09-mcp-verbs.md)
