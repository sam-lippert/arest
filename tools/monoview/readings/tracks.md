# Measured layout

<!-- A row and a column use the same axis contract. Position is one-based
     as in the other authored readings. The evaluator converts it to a
     zero-based offset exactly once. A measurement belongs to the current
     request. The same child can have different spans on different axes. -->

Layout Axis(.id) is an entity type.
Layout Track(.id) is an entity type.
Layout Child(.id) is an entity type.
Track Quantity is a value type.
Track Count is a value type.
Track Kind is a value type.

Layout Axis contains Layout Track at Position.
  Each Layout Axis, Position combination occurs at most once in the population of Layout Axis contains Layout Track at Position.
  Each Layout Axis, Layout Track combination occurs at most once in the population of Layout Axis contains Layout Track at Position.
Layout Track uses Contract Option.
  Each Layout Track uses exactly one Contract Option.
Contract Option specifies Track Kind.
  Each Contract Option specifies at most one Track Kind.
Layout Track has Track Quantity.
  Each Layout Track has at most one Track Quantity.

Layout Child implements Surface Contract.
  Each Layout Child implements exactly one Surface Contract.
Layout Child takes visibility from Contract Option.
  Each Layout Child takes visibility from exactly one Contract Option.
Layout Axis places Layout Child from Position across Track Count.
  Each Layout Axis, Layout Child combination occurs at most once in the population of Layout Axis places Layout Child from Position across Track Count.

Contract Option 'iFactr.UI.LayoutUnitType.Auto' specifies Track Kind 'Auto'.
Contract Option 'iFactr.UI.LayoutUnitType.Absolute' specifies Track Kind 'Absolute'.
Contract Option 'iFactr.UI.LayoutUnitType.Star' specifies Track Kind 'Star'.

Layout Track has Track Kind. *
* Layout Track has Track Kind iff that Layout Track uses some Contract Option and that Contract Option specifies that Track Kind.
