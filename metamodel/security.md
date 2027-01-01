# Security

<!--
## Description
The address blocks a federation should not reach, and who may see and do what. A block is a fact, so an operator adds
one, say 100.64.0.0/10 of RFC 6598, or takes one away, and no host holds a list of its own.
-->

## Value Types

CIDR Block is a value type.
  The data type of CIDR Block is text.
Block Kind is a value type.
  The possible values of Block Kind are 'internal-loopback', 'private-rfc1918', 'link-local', 'ipv6-loopback', 'ipv6-link-local', 'ipv6-unique-local'.
  The data type of Block Kind is text.

## Fact Types

### CIDR Block
CIDR Block has Block Kind.
  Each CIDR Block has exactly one Block Kind.

### Authorization
<!-- Permission is restriction by authorization and
     authentication. A caller sees, and may take, only the controls it is
     authorized for (AREST.tex, Theorem thm:hateoas: links_c(e) is nav(e) and
     transitions(status(e)) intersected with auth_P(c)). An application grants
     authorization in plain readings, by derivation rules over this fact type,
     and a function that decides authentication is bound to its predicate
     (Predicate has Module Path, Symbol Name); no syntax beyond FORML. -->
User is authorized for Permission on Function. +
  Each User, Permission, Function combination occurs at most once in the population of User is authorized for Permission on Function.

User is authenticated.

<!-- DENY BY DEFAULT, GRANTED BY FACTS. A user only has read
     or write access to a resource if their group or user has that permission,
     so resources are deny-by-default unless users are not included in the
     universe of discourse or access permissions are given for any user on a
     resource. There is no custom FORML syntax or magic phrase:
     permissions are set via permission fact verbalizations, and groups are
     both roles and organizations.
     A permission is a fact of one of four fact types, verbalized like any
     instance fact:
       to one user        User 'u' is authorized for Permission 'create' on Function 'F'.
       to a role          Access Role 'admin' is authorized for Permission 'create' on Function 'F'.
       to an organization Organization 'o' is authorized for Permission 'read' on Function 'F'.
                          (organizations.md, where a User belongs to an Organization)
       to any user        Object Type 'F' has Permission 'read'.   (core.md)
     A user is authorized for what is granted to the user, to a role the user
     has, or to an organization the user belongs to; everything else is denied.
     A grant on an entity type is a grant on all its columns, the fact types
     its table holds. A fact type with a table of its own is granted by its own
     name. A column that has a grant of its own is open only to those that
     grant names, so access is controlled down to the column.
     The any-user grant and the open case -- an application whose readings
     declare no User at all -- are read where the controls are computed
     (auth:links), not multiplied out per user here. There is no
     `It is permitted that` feature;
     permissions work via canonical FORML, and access
     is only ever these facts.
     Access Role, not Role: Role is the ORM role (core.md). -->
Access Role is an entity type.
Access Role is a subtype of Object Type Instance.

User has Access Role.
  Each User, Access Role combination occurs at most once in the population of User has Access Role.

Access Role is authorized for Permission on Function.
  Each Access Role, Permission, Function combination occurs at most once in the population of Access Role is authorized for Permission on Function.

+ User is authorized for Permission on Function if that User has some Access Role and that Access Role is authorized for that Permission on that Function.

## Deontic Constraints

### A federation reaches no address of its own network

<!-- A URL is judged as it is written, by the function its predicate carries (functions.md): one that writes an address
     in a CIDR Block below, or the name localhost. Another name says no address, and no host looks it up to judge it. -->
Federation reaches into CIDR Block. *
  Each Federation, CIDR Block combination occurs at most once in the population of Federation reaches into CIDR Block.
* Federation reaches into CIDR Block iff that Federation has some URL and that CIDR Block has some Block Kind and that URL is in address block that CIDR Block.
It is forbidden that some Federation reaches into some CIDR Block.

## Instance Facts

<!-- The loopback, link-local and private address blocks (RFC 1122, 1918, 3927, 4193, 4291). An address that says no
     host, 0.0.0.0 or ::, reaches the host that asks, as its loopback address does. -->
CIDR Block '127.0.0.0/8' has Block Kind 'internal-loopback'.
CIDR Block '0.0.0.0/8' has Block Kind 'internal-loopback'.
CIDR Block '10.0.0.0/8' has Block Kind 'private-rfc1918'.
CIDR Block '169.254.0.0/16' has Block Kind 'link-local'.
CIDR Block '192.168.0.0/16' has Block Kind 'private-rfc1918'.
CIDR Block '172.16.0.0/12' has Block Kind 'private-rfc1918'.
CIDR Block '::1/128' has Block Kind 'ipv6-loopback'.
CIDR Block '::/128' has Block Kind 'ipv6-loopback'.
CIDR Block 'fe80::/10' has Block Kind 'ipv6-link-local'.
CIDR Block 'fc00::/7' has Block Kind 'ipv6-unique-local'.

<!-- Who a call is asked as. A server that no provider names a User for says this beside each answer, with the address it
     asked and what that answered, since a caller who sees nothing would otherwise not know why. -->
Function 'login' has Description 'Names the User that a call is asked as. Where the identity provider (AREST_LOGIN_URL) names none for the login the server was started with (AREST_LOGIN), the call is asked as an anonymous caller, who sees only what permits anonymous access. The provider is asked again at the next call.'.

<!-- In the organizations vocabulary: Domain 'security' has Access 'public'. -->
Domain 'security' has Description 'Who may see and do what, and the address blocks a federation should not reach.'.
