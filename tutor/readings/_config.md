# The tutor's own configuration

<!-- What holds for every domain of the tutor: which service the customers of a payment provider live at. -->

## Entity Types

Payer(.Payer Id) is an entity type.

## Value Types

Payer Id is a value type.

## Readings

Payer has Email.
  Each Payer has at most one Email.

## Instance Facts

### Federation

<!-- The sentences say where a Payer lives and how it is read. Nothing is sent until the connection has a send mode,
and no credential stands here: its sentence goes into a .env file of the package (docs/08-federation.md). -->

Domain 'tutor' connects to Federation 'payments'.
Federation 'payments' has URL 'https://payments.example.com/v1'.
Federation 'payments' authenticates with Header 'Authorization'.
Federation 'payments' has Prefix 'Bearer '.
Federation 'payments' speaks REST Dialect 'payload'.
Object Type 'Payer' is backed by Federation 'payments'.
Object Type 'Payer' has URI '/payers'.
Object Type 'Payer' is identified at JSON Path 'id'.
Fact Type 'Payer has Email' is federated at JSON Path 'email|lower'.
