# Presentation contracts

<!-- A contract is a description, independent of the views and controls
     that implement it. A member belongs to the interface that declares
     it. A derived interface exposes that same member. Neither a redeclared
     name nor a different overload changes the owner. -->

Domain 'presentation contracts' has Description 'Shared interface declarations, their inheritance and their rendering boundaries.'.

Surface Contract(.id) is an entity type.
Contract Member(.id) is an entity type.
Member Argument(.id) is an entity type.
Contract Option(.id) is an entity type.

Contract Origin is a value type.
Contract Form is a value type.
Member Form is a value type.
Member Name is a value type.
Signature Type is a value type.
Argument Name is a value type.
Argument Mode is a value type.
Option Code is a value type.

Surface Contract has Contract Origin.
  Each Surface Contract has exactly one Contract Origin.
Surface Contract has Contract Form.
  Each Surface Contract has exactly one Contract Form.
Surface Contract extends Surface Contract.
Surface Contract references external Signature Type.
Surface Contract declares Contract Member.
  For each Contract Member, exactly one Surface Contract declares that Contract Member.

Contract Member has Member Name.
  Each Contract Member has exactly one Member Name.
Contract Member has Member Form.
  Each Contract Member has exactly one Member Form.
<!-- The signature type is the value type for a field or property, the
     callback type for an event, or the result type for a method. -->
Contract Member has Signature Type.
  Each Contract Member has exactly one Signature Type.
Contract Member is readable.
Contract Member is writable.
Contract Member is obsolete.
Contract Member requires native support.

Contract Member takes Member Argument at Position.
  Each Contract Member, Position combination occurs at most once in the population of Contract Member takes Member Argument at Position.
  Each Contract Member, Member Argument combination occurs at most once in the population of Contract Member takes Member Argument at Position.
Member Argument has Argument Name.
  Each Member Argument has exactly one Argument Name.
Member Argument has Argument Mode.
  Each Member Argument has exactly one Argument Mode.
Member Argument has Signature Type.
  Each Member Argument has exactly one Signature Type.

Surface Contract permits Contract Option.
  For each Contract Option, exactly one Surface Contract permits that Contract Option.
Contract Option has Option Code.
  Each Contract Option has exactly one Option Code.
Surface Contract permits combined options.

Surface Contract is paired through Function.
  Each Surface Contract is paired through at most one Function.

Surface Contract exposes Contract Member. *
* Surface Contract exposes Contract Member if that Surface Contract declares that Contract Member.
* Surface Contract1 exposes Contract Member if Surface Contract1 extends Surface Contract2 and Surface Contract2 exposes that Contract Member.
