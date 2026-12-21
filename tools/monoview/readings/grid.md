# Layout instructions

<!-- The instructor supplies a design. A child has stable identity across
     designs. Its order belongs to the design, not to the order in which
     facts reached the store. Without a placement on an axis the child
     requests an automatic index and a span of one. -->

Layout Grid(.id) is an entity type.
Layout Edge is a value type.
  The possible values of Layout Edge are 'left', 'top', 'right', 'bottom'.
Layout Length is a value type.
Alignment Name is a value type.

Layout Grid takes columns from Layout Axis.
  Each Layout Grid takes columns from exactly one Layout Axis.
Layout Grid takes rows from Layout Axis.
  Each Layout Grid takes rows from exactly one Layout Axis.
Layout Grid includes Layout Child at Position.
  Each Layout Grid, Layout Child combination occurs at most once in the population of Layout Grid includes Layout Child at Position.
  Each Layout Grid, Position combination occurs at most once in the population of Layout Grid includes Layout Child at Position.
Layout Grid has padding of Layout Length on Layout Edge.
  Each Layout Grid, Layout Edge combination occurs at most once in the population of Layout Grid has padding of Layout Length on Layout Edge.
Layout Child has margin of Layout Length on Layout Edge.
  Each Layout Child, Layout Edge combination occurs at most once in the population of Layout Child has margin of Layout Length on Layout Edge.
Layout Child takes horizontal alignment from Contract Option.
  Each Layout Child takes horizontal alignment from exactly one Contract Option.
Layout Child takes vertical alignment from Contract Option.
  Each Layout Child takes vertical alignment from exactly one Contract Option.

Contract Option specifies Alignment Name.
  Each Contract Option specifies at most one Alignment Name.

Contract Option 'iFactr.UI.HorizontalAlignment.Left' specifies Alignment Name 'Left'.
Contract Option 'iFactr.UI.HorizontalAlignment.Center' specifies Alignment Name 'Center'.
Contract Option 'iFactr.UI.HorizontalAlignment.Right' specifies Alignment Name 'Right'.
Contract Option 'iFactr.UI.HorizontalAlignment.Stretch' specifies Alignment Name 'Stretch'.
Contract Option 'iFactr.UI.VerticalAlignment.Top' specifies Alignment Name 'Top'.
Contract Option 'iFactr.UI.VerticalAlignment.Center' specifies Alignment Name 'Center'.
Contract Option 'iFactr.UI.VerticalAlignment.Bottom' specifies Alignment Name 'Bottom'.
Contract Option 'iFactr.UI.VerticalAlignment.Stretch' specifies Alignment Name 'Stretch'.

Surface Contract supports label wrapping.
Surface Contract 'iFactr.UI.Controls.ILabel' supports label wrapping.

Layout Child can be measured. *
* Layout Child can be measured iff that Layout Child implements some Surface Contract and that Surface Contract exposes Contract Member 'iFactr.UI.Controls.IElement.Measure(Size)'.
Layout Child supports label wrapping. *
* Layout Child supports label wrapping iff that Layout Child implements some Surface Contract and that Surface Contract supports label wrapping.
