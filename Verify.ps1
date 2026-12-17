[CmdletBinding()]
param(
    [ValidateSet("Core", "All", "Revised")]
    [string] $Mode = "All",
    [string] $LibraryRoot = "D:\ShapiroLean"
)
# Use only the source being checked and official dependencies.
# The local installation is optional. The fallback uses the Lake project.
$ErrorActionPreference = "Stop"
$oldLeanPath = $env:LEAN_PATH
$oldPath = $env:Path
$entry = "Shapiro$Mode.lean"
$bin = Join-Path $LibraryRoot "lean-4.24.0-windows\bin"
$mathlib = Join-Path $LibraryRoot "mathlib4-4.24.0"
Push-Location -LiteralPath $PSScriptRoot
try {
    $env:LEAN_PATH = $null
    $flags = @("-t0", "-j4", "-DwarningAsError=true", $entry)
    if ((Test-Path -LiteralPath "$bin\lean.exe") -and
        (Test-Path -LiteralPath "$mathlib\.lake\build\lib\lean\Mathlib")) {
        $env:Path = "$bin;$oldPath"
        $paths = @("$mathlib\.lake\build\lib\lean")
        $deps = (Get-Content -LiteralPath "$mathlib\lake-manifest.json" -Raw -Encoding UTF8 |
            ConvertFrom-Json).packages
        foreach ($dep in $deps) {
            $paths += "$mathlib\.lake\packages\$($dep.name)\.lake\build\lib\lean"
        }
        $env:LEAN_PATH = $paths -join [IO.Path]::PathSeparator
        & "$bin\lean.exe" --version
        if ($LASTEXITCODE -ne 0) { throw "Lean is not available." }
        & "$bin\lean.exe" @flags
    } else {
        if (-not (Get-Command lake -ErrorAction SilentlyContinue)) {
            throw "Install Lean via elan and run lake exe cache get in this directory first."
        }
        & lake env lean --version
        if ($LASTEXITCODE -ne 0) { throw "Lake environment error." }
        & lake env lean @flags
    }
    if ($LASTEXITCODE -ne 0) { throw "Lean verification failed ($LASTEXITCODE)." }
    Write-Output "LEAN EXIT 0  $entry"
} finally {
    $env:LEAN_PATH = $oldLeanPath
    $env:Path = $oldPath
    Pop-Location
}
