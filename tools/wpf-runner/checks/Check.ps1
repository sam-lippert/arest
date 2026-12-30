# Run in a fresh PowerShell 7.6+ STA process after building the Release client.
# Both clients draw the same wire fixture. Only -Events uses a test server.
param([switch]$Events)
$ErrorActionPreference = 'Stop'
Add-Type -AssemblyName PresentationFramework
Add-Type -Path (Join-Path $PSScriptRoot '../bin/Release/net10.0-windows/arest-wpf.dll')
$fixture = Get-Content -Raw -LiteralPath (Join-Path $PSScriptRoot 'frame.json')
$pane = [Arest.Wpf.Pane]::new('detail')
$frame = [Arest.Wpf.Frame]::From([Arest.Wpf.Json]::Parse($fixture), 200)
$view = [Arest.Wpf.Screen]::Draw($frame.Panes[0].Value, $pane)
$items = $view.Content.Children
$script:sent = ''
$script:approved = $false
[Arest.Wpf.Controls]::Navigator = {
    param($address, $origin)
    if ($origin -ne 'detail') { throw "Unexpected source $origin" }
    $script:sent = [Arest.Wpf.Json]::Write($address)
}
[Arest.Wpf.Controls]::Confirm = {
    param($title, $question)
    if ($title -ne 'Remove' -or $question -ne 'Remove record 42?') { throw 'Lost confirmation text' }
    return $script:approved
}
function Test-ArestButton([int]$index, [string]$expected) {
    $script:sent = ''
    $items[$index].RaiseEvent([Windows.RoutedEventArgs]::new([Windows.Controls.Primitives.ButtonBase]::ClickEvent))
    if ($script:sent -cne $expected) { throw "Button $index sent '$script:sent', expected '$expected'" }
}
function Measure-ArestFrame([int]$width) {
    $view.Measure([Windows.Size]::new($width, 520))
    $view.Arrange([Windows.Rect]::new(0, 0, $width, 520))
    $view.UpdateLayout()
    $top = $items[1].TranslatePoint([Windows.Point]::new(0, 0), $view.Content).Y
    if ($top -lt $items[0].ActualHeight + 12) { throw 'Overlapping flow rows' }
    return $items[0].ActualHeight
}
if ([Windows.Automation.AutomationProperties]::GetName($items[1]) -ne 'Name') { throw 'Missing accessible name' }
if ($items[3].IsEnabled -or $items[8].IsEnabled) { throw 'Disabled control is active' }
$items[1].Text = ''
Test-ArestButton 4 ''
$items[1].Text = 'draft'
$items[2].Text = ''
if ((Measure-ArestFrame 230) -le (Measure-ArestFrame 760) -or $script:sent) { throw 'Resize did not reflow cleanly' }
$update = '[["submit",["Record","42"],"update",[["revision","a"]]],["1","draft"],["2",""]]'
Test-ArestButton 4 $update
$pending = [Arest.Wpf.Program]::Pending([Arest.Wpf.Json]::Parse($update))
if ($pending.Children[0].Text -cne 'Saving changes…' -or !$pending.Children[1].IsIndeterminate) { throw 'No pending save indicator' }
if ($null -ne [Arest.Wpf.Program]::Pending(@('Record','42'))) { throw 'Read shown as a write' }
foreach ($start in @(@('', '[]'), @('Record/a%2Fb%20c', '["Record","a/b c"]'), @('/Record/', '["Record"]'), @('["Record","42"]', '["Record","42"]'))) {
    $path = [Arest.Wpf.Json]::Write([Arest.Wpf.Program]::Address($start[0]))
    if ($path -cne $start[1]) { throw "Address '$($start[0])' read as $path" }
}
Test-ArestButton 6 '[["submit",["Record"],"create",[]],["1","second"]]'
Test-ArestButton 7 ''
$script:approved = $true
Test-ArestButton 7 '[["submit",["Record","42"],"delete",[["revision","a"]]]]'
Test-ArestButton 8 ''
Test-ArestButton 9 '["Record"]'
Test-ArestButton 10 '["Record","43"]'
Test-ArestButton 12 '[["submit","Record","42","edit"],["1","event"]]'
function Test-ArestReply([int]$status, [string]$response, [string]$name, [string]$note) {
    $reply = [Arest.Wpf.Frame]::From([Arest.Wpf.Json]::Parse($response), $status, [Arest.Wpf.Json]::Parse($update))
    $fields = [Arest.Wpf.Screen]::Draw($reply.Panes[0].Value, [Arest.Wpf.Pane]::new('detail')).Content.Children
    if ($fields[1].Text -cne $name -or $fields[2].Text -cne $note -or $fields[5].Text -cne 'second' -or $fields[11].Text -cne 'event') {
        throw 'Draft crossed a command, resource or revision boundary'
    }
}
Test-ArestReply 422 $fixture 'draft' ''
Test-ArestReply 422 ($fixture.Replace('"42"', '"43"')) 'first' 'old'
Test-ArestReply 422 ($fixture.Replace('"revision","a"', '"revision","b"')) 'first' 'old'
Test-ArestReply 409 $fixture 'first' 'old'
Test-ArestReply 200 $fixture 'first' 'old'
$multi = [Arest.Wpf.Json]::Parse($fixture.Replace('"second"', '"one\ntwo\r\nthree"'))
$reply = [Arest.Wpf.Frame]::From($multi, 200)
$items = [Arest.Wpf.Screen]::Draw($reply.Panes[0].Value, [Arest.Wpf.Pane]::new('detail')).Content.Children
Test-ArestButton 6 '[["submit",["Record"],"create",[]],["1","one\ntwo\r\nthree"]]'
$fresh = [Arest.Wpf.Screen]::Draw($frame.Panes[0].Value, [Arest.Wpf.Pane]::new('detail'))
if ($fresh.RestoreDrafts($view)) { throw 'Matching witness reported a lost edit' }
$items = $fresh.Content.Children
Test-ArestButton 4 $update
$changed = [Arest.Wpf.Frame]::From([Arest.Wpf.Json]::Parse($fixture.Replace('"revision","a"', '"revision","b"')), 200)
$stale = [Arest.Wpf.Screen]::Draw($changed.Panes[0].Value, [Arest.Wpf.Pane]::new('detail'))
if (-not $stale.RestoreDrafts($view)) { throw 'Missing warning for changed witness' }
if ($stale.Content.Children[1].Text -cne 'first') { throw 'Stale live draft' }

$design = Get-Content -Raw -LiteralPath (Join-Path $PSScriptRoot 'fields.json')
$rows = [Arest.Wpf.Frame]::From([Arest.Wpf.Json]::Parse($design), 200).Panes[0].Value
$typed = [Arest.Wpf.Screen]::Draw($rows, [Arest.Wpf.Pane]::new('detail'))
$items = $typed.Content.Children
$expected = '[["submit",["Record"],"create",[]],["1","T"],["2","green"],["3",""],["4","2026-12-10"],["5","14:26"],["6","a\nb"],["7",""],["8","one"],["9","two"]]'
if ($items[0] -isnot [Windows.Controls.CheckBox] -or $items[1] -isnot [Windows.Controls.ComboBox] -or
    $items[2] -isnot [Windows.Controls.Slider] -or $items[3] -isnot [Windows.Controls.DatePicker] -or
    -not $items[5].AcceptsReturn -or $items[6] -isnot [Windows.Controls.PasswordBox] -or
    $items[8].TextAlignment -ne 'Right') { throw 'Wrong field control' }
Test-ArestButton 9 $expected
$items[0].IsChecked = $false
$items[1].SelectedItem = 'red'
$items[2].Value = 6
$items[6].Password = 'private'
$other = [Arest.Wpf.Screen]::Draw($rows, [Arest.Wpf.Pane]::new('detail'))
if (-not $other.RestoreDrafts($typed)) { throw 'Missing warning for cleared password' }
$items = $other.Content.Children
Test-ArestButton 9 ($expected.Replace('"T"', '""').Replace('green', 'red').Replace('"3",""', '"3","6"'))
foreach ($i in 0..52) {
    $flag = if ($i -eq 52) { 'T' } else { 'F' }
    $rows += ,@('button', 8, (604 + $i * 60), 404, 52, @(@('Title', "Link $i"), @('Selected', $flag), @('NavigationLink', @('Record', "$i"))))
}
$paged = [Arest.Wpf.Screen]::Draw($rows, [Arest.Wpf.Pane]::new('detail'))
$items = $paged.Content.Children
$bar = $paged.Children[0].Children[1]
if ($items[62].Visibility -ne 'Visible' -or $items[10].Visibility -eq 'Visible') { throw 'Selection not visible' }
$bar.Children[1].Children[0].RaiseEvent([Windows.RoutedEventArgs]::new([Windows.Controls.Primitives.ButtonBase]::ClickEvent))
if ($items[62].Visibility -eq 'Visible' -or $items[10].Visibility -ne 'Visible') { throw 'Previous page failed' }
$bar.Children[0].Children[1].Text = 'LINK 52'
if ($items[62].Visibility -ne 'Visible' -or $items[10].Visibility -eq 'Visible') { throw 'Search failed' }
Test-ArestButton 9 $expected
Test-ArestButton 62 '["Record","52"]'
$script:approved = $false
[Arest.Wpf.Controls]::Confirm = {
    param($title, $question)
    if ($title -ne 'Unsaved changes' -or $question -ne 'Discard unsaved changes?') { throw 'Wrong discard prompt' }
    return $script:approved
}
function Test-ArestDeparture($current, $address, $from, $expected) {
    $allowed = [Arest.Wpf.Controls]::CanLeave([Arest.Wpf.Controls+View[]]@($current), $address, $from)
    if ($allowed -ne $expected) { throw "Expected departure $expected for $from / $address" }
}
$request = [Arest.Wpf.Json]::Parse($update)
$parent = @('Record')
Test-ArestDeparture $view $parent 'master' $false
Test-ArestDeparture $view $null $null $false
Test-ArestDeparture $view $request 'detail' $true
Test-ArestDeparture $view $request 'master' $false
Test-ArestDeparture $typed $null $null $false
Test-ArestDeparture $fresh $parent 'detail' $false
Test-ArestDeparture $stale $parent 'detail' $true
$rejected = [Arest.Wpf.Frame]::From([Arest.Wpf.Json]::Parse($fixture), 422, $request)
Test-ArestDeparture ([Arest.Wpf.Screen]::Draw($rejected.Panes[0].Value, [Arest.Wpf.Pane]::new('detail'))) $parent 'detail' $false
$view.Content.Children[5].Text = 'other form'
Test-ArestDeparture $view $request 'detail' $false
$script:approved = $true
Test-ArestDeparture $view $parent 'detail' $true
$script:approved = $false
$view.Content.Children[5].Text = 'second'
$view.Content.Children[1].Text = 'first'
$view.Content.Children[2].Text = 'old'
Test-ArestDeparture $view $parent 'detail' $true
if ($Events) {
    $platform = [Arest.Wpf.Platform]::new(780, [Arest.Wpf.Registry]::RegisteredNames())
    $platform.Placed.Add($frame.Panes[0])
    $view.Content.Children[1].Text = 'unsent'
    $script:seen = [Collections.Generic.List[string]]::new()
    $dispatcher = [Windows.Threading.Dispatcher]::CurrentDispatcher
    $loop = [Windows.Threading.DispatcherFrame]::new()
    $timer = [Windows.Threading.DispatcherTimer]::new()
    $timer.Interval = [TimeSpan]::FromSeconds(15)
    $timer.Add_Tick({ $loop.Continue = $false })
    $timer.Start()
    $stream = [Arest.Wpf.LiveFrames]::new($platform, {
        param($reading)
        $next = [Arest.Wpf.Screen]::Draw($reading.Panes[0].Value, [Arest.Wpf.Pane]::new('detail'))
        $null = $next.RestoreDrafts($view)
        $script:seen.Add($next.Content.Children[1].Text)
        if ($script:seen.Count -ge 2) { $loop.Continue = $false }
    })
    try {
        [Windows.Threading.Dispatcher]::PushFrame($loop)
        if (($script:seen -join ',') -cne 'unsent,changed') { throw "Unexpected event reads $script:seen" }
    }
    finally { $stream.Dispose(); $timer.Stop() }
}
Write-Output 'WPF frame checks passed'
