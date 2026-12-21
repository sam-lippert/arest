# Development audit only. Run with PowerShell 7. The reader needs no source checkout.
using namespace Microsoft.CodeAnalysis.CSharp
using namespace Microsoft.CodeAnalysis.CSharp.Syntax

param(
    [string] $Source = (Join-Path $PSScriptRoot '../../../iFactr-UI'),
    [string] $Destination = (Join-Path $PSScriptRoot 'readings/interfaces.md'),
    [switch] $Write,
    [switch] $PassThru
)
$ErrorActionPreference = 'Stop'
$Source = (Resolve-Path -LiteralPath $Source).Path
$lines = [Collections.Generic.List[string]]::new()
$contracts = [Collections.Generic.SortedDictionary[string,object]]::new([StringComparer]::Ordinal)
$memberIds = [Collections.Generic.HashSet[string]]::new([StringComparer]::Ordinal)

function Add-Sentence([string] $sentence) {
    if ($sentence -match "[\r\n]") { throw "Multiline declaration $sentence" }
    $lines.Add("$sentence.")
}

function Add-Member([string] $owner, [string] $name, [string] $form, [string] $result, $node) {
    $id = "$owner.$name"
    if ($form -in 'method','callback') {
        $types = foreach ($arg in $node.ParameterList.Parameters) { ($arg.Modifiers.ToString() + ' ' + $arg.Type).Trim() }
        $id += '(' + ($types -join ', ') + ')'
    }
    if (!$memberIds.Add($id)) { throw "Ambiguous member $id" }
    $subject = "Contract Member '$id'"
    Add-Sentence "Surface Contract '$owner' declares $subject"
    Add-Sentence "$subject has Member Name '$name'"
    Add-Sentence "$subject has Member Form '$form'"
    Add-Sentence "$subject has Signature Type '$result'"
    foreach ($attr in $node.AttributeLists.Attributes) {
        if ($null -eq $attr) { continue }
        switch ($attr.Name.ToString()) {
            Obsolete { Add-Sentence "$subject is obsolete" }
            NativeOnly { Add-Sentence "$subject requires native support" }
            default { throw "Check attribute $attr on $id" }
        }
    }
    if ($form -eq 'property') {
        foreach ($accessor in $node.AccessorList.Accessors) {
            if ($accessor.Modifiers.Count) { continue }
            switch ($accessor.Keyword.Text) {
                get { Add-Sentence "$subject is readable" }
                set { Add-Sentence "$subject is writable" }
                default { throw "Unknown accessor on $id" }
            }
        }
    }
    if ($form -eq 'field') {
        Add-Sentence "$subject is readable"
        if ($node.Modifiers.Text -cnotcontains 'readonly') { Add-Sentence "$subject is writable" }
    }
    $i = 0
    foreach ($parameter in $node.ParameterList.Parameters) {
        if ($parameter.Default -or $parameter.AttributeLists.Count) { throw "Check parameter $parameter on $id" }
        $i++
        $arg = "Member Argument '$id.$i'"
        $mode = if ($parameter.Modifiers.Count) { $parameter.Modifiers.ToString() } else { 'value' }
        Add-Sentence "$subject takes $arg at Position '$i'"
        Add-Sentence "$arg has Argument Name '$($parameter.Identifier.Text)'"
        Add-Sentence "$arg has Argument Mode '$mode'"
        Add-Sentence "$arg has Signature Type '$($parameter.Type)'"
    }
}

# Use the syntax tree, including empty, generic and obsolete declarations.
# Omit binaries, generated build outputs and target-specific MonoCross projects.
$files = Get-ChildItem -LiteralPath "$Source/iFactr.UI","$Source/MonoCross/Navigation" -Filter '*.cs' -File -Recurse
foreach ($file in $files) {
    if ($file.FullName -match '[/\\](bin|obj)[/\\]') { continue }
    $origin = if ($file.FullName -match '[/\\]MonoCross[/\\]') { 'MonoCross' }
              elseif ($file.FullName -match '[/\\]MonoView[/\\]') { 'MonoView' } else { 'iFactr' }
    $tree = [CSharpSyntaxTree]::ParseText([IO.File]::ReadAllText($file.FullName))
    foreach ($node in $tree.GetRoot().DescendantNodes()) {
        $form = if ($node -is [InterfaceDeclarationSyntax]) { 'interface' }
                elseif ($node -is [EnumDeclarationSyntax] -and ($origin -eq 'MonoView' -or
                        ($origin -eq 'iFactr' -and $file.DirectoryName -eq (Join-Path $Source 'iFactr.UI') -and
                         $file.Name -in 'Link.cs','Pane.cs','FormFactor.cs'))) { 'enumeration' }
                elseif ($origin -eq 'MonoView' -and $node -is [DelegateDeclarationSyntax]) { 'callback' }
                elseif ($origin -eq 'MonoView' -and $node -is [StructDeclarationSyntax]) { 'record' }
                elseif ($node -is [ClassDeclarationSyntax] -and
                        (($origin -eq 'MonoView' -and ($node.Identifier.Text -match 'EventArgs$' -or
                         $node.Identifier.Text -in 'Section','Binding','ContentCell','HeaderedControlCell','Instructor')) -or
                         ($node.Identifier.Text -eq 'Link' -and $node.Parent.Name.ToString() -eq 'iFactr.UI'))) { 'record' }
                else { continue }
        if ($node.Modifiers.Text -cnotcontains 'public') { continue }
        if ($node.ContainsDiagnostics -or $node.Parent -isnot [NamespaceDeclarationSyntax]) {
            throw "Check declaration $($node.Identifier) in $file"
        }
        $ns = $node.Parent.Name.ToString()
        $short = $node.Identifier.Text + $node.TypeParameterList
        $contracts.Add("$ns.$short", @{ origin = $origin; node = $node; short = $short; ns = $ns; form = $form })
    }
}
$lines.Add('# Shared interface declarations')
$lines.Add('')
$lines.Add('<!-- Generated by Export-Contracts.ps1. Identities include namespaces and overloads. -->')
foreach ($id in $contracts.Keys) {
    $c = $contracts[$id]
    $node = $c.node
    $subject = "Surface Contract '$id'"
    $lines.Add('')
    Add-Sentence "$subject has Contract Origin '$($c.origin)'"
    Add-Sentence "$subject has Contract Form '$($c.form)'"
    if ($c.form -eq 'enumeration') {
        if ($node.AttributeLists.Attributes | Where-Object { $_ -and $_.Name.ToString() -eq 'Flags' }) { Add-Sentence "$subject permits combined options" }
        $code = 0
        foreach ($option in $node.Members) {
            if ($option.EqualsValue) { $code = [int]$option.EqualsValue.Value.ToString() }
            $entry = "Contract Option '$id.$($option.Identifier.Text)'"
            Add-Sentence "$subject permits $entry"
            Add-Sentence "$entry has Option Code '$code'"
            $code++
        }
        continue
    }
    if ($c.form -eq 'callback') {
        Add-Member $id 'Invoke' 'callback' $node.ReturnType $node
        continue
    }
    foreach ($base in $node.BaseList.Types) {
        $short = $base.Type.ToString()
        $local = "$($c.ns).$short"
        if ($contracts.ContainsKey($local)) { Add-Sentence "$subject extends Surface Contract '$local'"; continue }
        $matchesByName = @($contracts.Keys | Where-Object { $contracts[$_].short -ceq $short })
        if ($matchesByName.Count -eq 1) { Add-Sentence "$subject extends Surface Contract '$($matchesByName[0])'" }
        elseif ($matchesByName.Count) { throw "Ambiguous base $short on $id" }
        else { Add-Sentence "$subject references external Signature Type '$short'" }
    }
    foreach ($m in $node.Members) {
        # Supporting records describe public instance data. Only abstract
        # operations are part of the contract on these types.
        if ($c.form -eq 'record' -and ($m.Modifiers.Text -cnotcontains 'public' -or
            $m.Modifiers.Text -ccontains 'static' -or $m.Modifiers.Text -ccontains 'const')) { continue }
        if ($m -is [FieldDeclarationSyntax]) {
            foreach ($v in $m.Declaration.Variables) { Add-Member $id $v.Identifier.Text 'field' $m.Declaration.Type $m }
        }
        elseif ($m -is [PropertyDeclarationSyntax]) { Add-Member $id $m.Identifier.Text 'property' $m.Type $m }
        elseif ($m -is [EventFieldDeclarationSyntax]) {
            foreach ($v in $m.Declaration.Variables) { Add-Member $id $v.Identifier.Text 'event' $m.Declaration.Type $m }
        }
        elseif ($m -is [EventDeclarationSyntax]) { Add-Member $id $m.Identifier.Text 'event' $m.Type $m }
        elseif ($c.form -eq 'record' -and $m.Modifiers.Text -cnotcontains 'abstract') { continue }
        elseif ($m -is [MethodDeclarationSyntax] -and !$m.TypeParameterList) { Add-Member $id $m.Identifier.Text 'method' $m.ReturnType $m }
        else { throw "Unhandled declaration $m on $id" }
    }
}
$text = ($lines -join [char]10) + [char]10
if ($PassThru) { return $lines }
if ($Write) { [IO.File]::WriteAllText($Destination, $text) }
elseif ($text -cne ([IO.File]::ReadAllText($Destination) -replace '\r\n', [char]10)) {
    throw "The source contracts differ. Review changes before regenerating with -Write."
}
Write-Output "$($contracts.Count) contracts, $($memberIds.Count) members"
