# The same field under two layout instructions

Layout Track 'editor' uses Contract Option 'iFactr.UI.LayoutUnitType.Auto'.
Layout Track 'heading' uses Contract Option 'iFactr.UI.LayoutUnitType.Star'.
Layout Track 'heading' has Track Quantity '1'.

Layout Child 'enabled' implements Surface Contract 'iFactr.UI.Controls.ISwitch'.
Layout Child 'enabled' takes visibility from Contract Option 'iFactr.UI.Visibility.Visible'.
Layout Child 'title' implements Surface Contract 'iFactr.UI.Controls.ILabel'.
Layout Child 'title' takes visibility from Contract Option 'iFactr.UI.Visibility.Visible'.
Layout Child 'validation' implements Surface Contract 'iFactr.UI.Controls.ILabel'.
Layout Child 'validation' takes visibility from Contract Option 'iFactr.UI.Visibility.Hidden'.
Layout Child 'hint' implements Surface Contract 'iFactr.UI.Controls.ILabel'.
Layout Child 'hint' takes visibility from Contract Option 'iFactr.UI.Visibility.Collapsed'.

Layout Axis 'leading' contains Layout Track 'heading' at Position '2'.
Layout Axis 'leading' contains Layout Track 'editor' at Position '1'.
Layout Axis 'leading' places Layout Child 'enabled' from Position '1' across Track Count '1'.
Layout Axis 'leading' places Layout Child 'title' from Position '2' across Track Count '1'.
Layout Axis 'leading' places Layout Child 'validation' from Position '1' across Track Count '2'.
Layout Axis 'leading' places Layout Child 'hint' from Position '1' across Track Count '2'.

Layout Axis 'trailing' contains Layout Track 'heading' at Position '1'.
Layout Axis 'trailing' contains Layout Track 'editor' at Position '2'.
Layout Axis 'trailing' places Layout Child 'enabled' from Position '2' across Track Count '1'.
Layout Axis 'trailing' places Layout Child 'title' from Position '1' across Track Count '1'.
Layout Axis 'trailing' places Layout Child 'validation' from Position '1' across Track Count '2'.
Layout Axis 'trailing' places Layout Child 'hint' from Position '1' across Track Count '2'.

Selection Request 'tap' raises Contract Member 'iFactr.UI.IGridCell.Selected'.
Selection Request 'accessory' raises Contract Member 'iFactr.UI.IGridCell.AccessorySelected'.
Selection Request 'handled' raises Contract Member 'iFactr.UI.IGridCell.Selected'.
Selection Request 'handled' is handled.

## Place the same field in two dimensions

Layout Grid 'before' takes columns from Layout Axis 'leading'.
Layout Grid 'after' takes columns from Layout Axis 'trailing'.
Layout Grid 'before' takes rows from Layout Axis 'lines'.
Layout Grid 'after' takes rows from Layout Axis 'lines'.

Layout Grid 'before' includes Layout Child 'validation' at Position '3'.
Layout Grid 'before' includes Layout Child 'title' at Position '2'.
Layout Grid 'before' includes Layout Child 'enabled' at Position '1'.
Layout Grid 'before' includes Layout Child 'hint' at Position '4'.
Layout Grid 'after' includes Layout Child 'enabled' at Position '1'.
Layout Grid 'after' includes Layout Child 'title' at Position '2'.
Layout Grid 'after' includes Layout Child 'validation' at Position '3'.
Layout Grid 'after' includes Layout Child 'hint' at Position '4'.

Layout Grid 'before' has padding of Layout Length '8' on Layout Edge 'left'.
Layout Grid 'before' has padding of Layout Length '8' on Layout Edge 'right'.
Layout Grid 'after' has padding of Layout Length '8' on Layout Edge 'left'.
Layout Grid 'after' has padding of Layout Length '8' on Layout Edge 'right'.

Layout Child 'enabled' has margin of Layout Length '4' on Layout Edge 'left'.
Layout Child 'enabled' has margin of Layout Length '4' on Layout Edge 'right'.
Layout Child 'enabled' takes horizontal alignment from Contract Option 'iFactr.UI.HorizontalAlignment.Center'.
Layout Child 'enabled' takes vertical alignment from Contract Option 'iFactr.UI.VerticalAlignment.Center'.
Layout Child 'title' takes horizontal alignment from Contract Option 'iFactr.UI.HorizontalAlignment.Stretch'.
Layout Child 'title' takes vertical alignment from Contract Option 'iFactr.UI.VerticalAlignment.Center'.
Layout Child 'validation' takes horizontal alignment from Contract Option 'iFactr.UI.HorizontalAlignment.Stretch'.
Layout Child 'validation' takes vertical alignment from Contract Option 'iFactr.UI.VerticalAlignment.Top'.
Layout Child 'hint' takes horizontal alignment from Contract Option 'iFactr.UI.HorizontalAlignment.Stretch'.
Layout Child 'hint' takes vertical alignment from Contract Option 'iFactr.UI.VerticalAlignment.Top'.

<!-- The horizontal placements come from the selected column axis. No
     row is supplied. The switch and title fit side by side. The next
     child spans both columns, so it must start on a later line. -->
