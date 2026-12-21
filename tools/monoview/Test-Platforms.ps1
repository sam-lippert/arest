# Optional source comparison. Neither the AREST reader nor the tests need these checkouts.
param([string] $Repos = (Join-Path $PSScriptRoot '../../..'))
$ErrorActionPreference = 'Stop'
$export = Join-Path $PSScriptRoot 'Export-Contracts.ps1'
& $export -Source (Join-Path $Repos 'iFactr-UI')
$reference = Get-Content -LiteralPath (Join-Path $PSScriptRoot 'readings/interfaces.md')
foreach ($name in 'Android', 'WPF', 'iOS', 'NETCF') {
    $source = Join-Path $Repos "iFactr-$name/iFactr.UI"
    $actual = & $export -Source $source -PassThru
    # These three copies have the tile grid. Their nested element grid
    # is commented out and their search result enum is absent.
    $exclude = if ($name -eq 'Android') { @() } else {
        @('iFactr.UI.Controls.IGrid', 'iFactr.UI.SearchFilterResult')
    }
    $omit = $false
    $expected = foreach ($line in $reference) {
        if ($line -cmatch "^Surface Contract '([^']+)' has Contract Origin ") {
            $omit = $exclude -ccontains $Matches[1]
        }
        if ($line -and !$omit) { $line }
    }
    $diff = Compare-Object -CaseSensitive -ReferenceObject $expected -DifferenceObject @($actual | Where-Object { $_ })
    if ($diff) { throw "$name differs from its reference declarations. First difference $($diff[0].InputObject)" }
    Write-Output "$name matches its reference declarations."
}
