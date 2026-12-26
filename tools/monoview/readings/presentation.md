# Presentation behavior

<!-- A pairing states which function draws a widget, independently of how
     much of the interface a particular renderer supports. Inherited
     members, event callbacks and layout instructions need no extra widgets. -->

Surface Contract 'iFactr.UI.IListView' is paired through Function 'render:listview'.
Surface Contract 'iFactr.UI.ISectionHeader' is paired through Function 'render:sectionheader'.
Surface Contract 'iFactr.UI.IGridCell' is paired through Function 'render:gridcell'.
Surface Contract 'iFactr.UI.Controls.ILabel' is paired through Function 'render:label'.
Surface Contract 'iFactr.UI.IRichContentCell' is paired through Function 'render:richcontentcell'.
Surface Contract 'iFactr.UI.Controls.ITextBox' is paired through Function 'render:textbox'.
Surface Contract 'iFactr.UI.Controls.IPasswordBox' is paired through Function 'render:passwordbox'.
Surface Contract 'iFactr.UI.Controls.ITextArea' is paired through Function 'render:textarea'.
Surface Contract 'iFactr.UI.Controls.IDatePicker' is paired through Function 'render:datepicker'.
Surface Contract 'iFactr.UI.Controls.ITimePicker' is paired through Function 'render:timepicker'.
Surface Contract 'iFactr.UI.Controls.ISelectList' is paired through Function 'render:selectlist'.
Surface Contract 'iFactr.UI.Controls.ISwitch' is paired through Function 'render:switch'.
Surface Contract 'iFactr.UI.Controls.ISlider' is paired through Function 'render:slider'.
Surface Contract 'iFactr.UI.Controls.IImage' is paired through Function 'render:image'.
Surface Contract 'iFactr.UI.Controls.IButton' is paired through Function 'render:button'.
Surface Contract 'iFactr.UI.IMenu' is paired through Function 'render:menu'.
Surface Contract 'iFactr.UI.IMenuButton' is paired through Function 'render:menubutton'.
Surface Contract 'iFactr.UI.ISearchBox' is paired through Function 'render:searchbox'.
Surface Contract 'iFactr.UI.IAlert' is paired through Function 'render:alert'.
Surface Contract 'iFactr.UI.ITabView' is paired through Function 'render:tabview'.
Surface Contract 'iFactr.UI.ITabItem' is paired through Function 'render:tabitem'.

## Visibility and selection

Contract Option reserves space.
Contract Option displays content.
Contract Option requests an indicator.
Contract Option requests a highlight.

Contract Option 'iFactr.UI.Visibility.Visible' reserves space.
Contract Option 'iFactr.UI.Visibility.Hidden' reserves space.
Contract Option 'iFactr.UI.Visibility.Visible' displays content.

Contract Option 'iFactr.UI.SelectionStyle.IndicatorOnly' requests an indicator.
Contract Option 'iFactr.UI.SelectionStyle.HighlightOnly' requests a highlight.
Contract Option 'iFactr.UI.SelectionStyle.Default' requests an indicator.
Contract Option 'iFactr.UI.SelectionStyle.Default' requests a highlight.

## Default action of a selection

<!-- An event raised for one target has no effect on the default action
     of the other. The result names a link property to consult. Only the
     navigation map can say whether a corresponding address is offered. -->

Selection Request(.id) is an entity type.
Selection Request raises Contract Member.
  Each Selection Request raises exactly one Contract Member.
Selection Request is handled.
Contract Member defaults to Contract Member.
  Each Contract Member defaults to at most one Contract Member.
Selection Request consults Contract Member. *
* Selection Request consults Contract Member2 iff that Selection Request raises Contract Member1 and Contract Member1 defaults to Contract Member2 and it is not true that that Selection Request is handled.

Contract Member 'iFactr.UI.IGridCell.Selected' defaults to Contract Member 'iFactr.UI.IGridCell.NavigationLink'.
Contract Member 'iFactr.UI.IGridCell.AccessorySelected' defaults to Contract Member 'iFactr.UI.IGridCell.AccessoryLink'.
