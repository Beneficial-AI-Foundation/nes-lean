<#
.SYNOPSIS
  Build LeanNES-windows-x86_64.zip (LeanNES.exe, and the command-line emulator nes.exe) from pinned sources,
  without network access. No game is built in or shipped.

.DESCRIPTION
  -Deps holds the files that veriapps-build.toml names for Windows, in this folder or one folder below. Their
  SHA-256 is checked. Everything is unpacked and built in -Work, which is wiped first: MSYS2 with its C compiler,
  Lean, Python and Tcl/Tk. Nothing is installed on the computer. Tcl writes down where it was installed, so the
  same -Work gives the same bytes.

  Adapted from LeanEdit (https://github.com/metegmark), Copyright (c) 2026 metegmark, MIT licence (the terms are
  those in LICENSE).

.EXAMPLE
  powershell -ExecutionPolicy Bypass -File SRC\packaging\windows\release.ps1 -Deps C:\deps -Out C:\out
#>
param(
    [Parameter(Mandatory = $true)] [string] $Deps,
    [Parameter(Mandatory = $true)] [string] $Out,
    [string] $Work = 'C:\lnes',
    [int] $Jobs = 4
)
$ErrorActionPreference = 'Stop'
$ProgressPreference = 'SilentlyContinue'
$Source = Split-Path -Parent (Split-Path -Parent (Split-Path -Parent (Split-Path -Parent $MyInvocation.MyCommand.Path)))
$Deps = (Resolve-Path $Deps).Path
New-Item -ItemType Directory -Force $Out | Out-Null
$Out = (Resolve-Path $Out).Path
if (-not $env:SOURCE_DATE_EPOCH) { throw 'Set SOURCE_DATE_EPOCH (the time of the commit, in seconds since 1970).' }
$env:TZ = 'UTC'
$env:PYTHONDONTWRITEBYTECODE = '1'
foreach ($name in 'CFLAGS', 'CPPFLAGS', 'LDFLAGS', 'CC', 'CXX', 'LEAN_PATH', 'LEAN_SYSROOT', 'LEAN_CC', 'LAKE_HOME',
                  'TCL_LIBRARY', 'TK_LIBRARY') {
    Remove-Item "Env:$name" -ErrorAction SilentlyContinue
}

function Invoke-Checked([string] $What, [scriptblock] $Block) {
    # Programs may write progress to the error output; only their exit status counts.
    $saved = $ErrorActionPreference
    $ErrorActionPreference = 'Continue'
    try { & $Block } finally { $ErrorActionPreference = $saved }
    if ($LASTEXITCODE -ne 0) { throw "$What failed with exit status $LASTEXITCODE" }
}

Write-Host '==> Checking the sources'
$Files = @{}
$Recipe = [IO.File]::ReadAllText((Join-Path $Source 'veriapps-build.toml'))
foreach ($m in [regex]::Matches($Recipe, 'file = "([^"]+)"\s+sha256 = "([0-9a-f]{64})"(\s+platforms = \["macos-arm64"\])?')) {
    if ($m.Groups[3].Success) { continue }
    $name = $m.Groups[1].Value
    $hit = Get-ChildItem -LiteralPath $Deps -Recurse -Depth 1 -File -Filter $name | Select-Object -First 1
    if (-not $hit) { throw "Missing $name in $Deps" }
    $hash = (Get-FileHash -Algorithm SHA256 -LiteralPath $hit.FullName).Hash.ToLower()
    if ($hash -ne $m.Groups[2].Value) { throw "Wrong SHA-256 of ${name}: $hash" }
    $Files[$name] = $hit.FullName
}
function Find-Source([string] $Pattern) {
    $name = @($Files.Keys | Where-Object { $_ -like $Pattern })
    if ($name.Count -ne 1) { throw "$Pattern matches $($name.Count) sources" }
    return $Files[$name[0]]
}

Write-Host "==> Unpacking into $Work"
if (Test-Path $Work) { Remove-Item -Recurse -Force $Work }
New-Item -ItemType Directory -Force $Work | Out-Null
$Work = (Resolve-Path $Work).Path
$Base = Find-Source 'msys2-base-*'
Invoke-Checked 'MSYS2' { & $Base -y "-o$Work" | Out-Null }
$Msys = Join-Path $Work 'msys64'
$Packages = Join-Path $Work 'packages'
New-Item -ItemType Directory -Force $Packages | Out-Null
foreach ($name in $Files.Keys) { if ($name -like '*.pkg.tar.zst') { Copy-Item $Files[$name] $Packages } }
$Tar = Join-Path $env:SystemRoot 'System32\tar.exe'
$Lean = Join-Path $Work 'lean'
$Python = Join-Path $Work 'python'
New-Item -ItemType Directory -Force $Lean, $Python | Out-Null
$LeanZip = Find-Source 'lean-*-windows.zip'
$PythonZip = Find-Source 'python-*'
Invoke-Checked 'Lean' { & $Tar -xf $LeanZip -C $Lean --strip-components=1 }
Invoke-Checked 'Python' { & $Tar -xf $PythonZip -C $Python }
Copy-Item (Join-Path $Python 'python.exe') (Join-Path $Python 'python3.exe')   # the name the tests' PNG and WAV checks call

$env:MSYSTEM = 'CLANG64'
$env:CHERE_INVOKING = '1'
$env:MSYS2_PATH_TYPE = 'strict'
$env:PATH = "$Python;$Msys\clang64\bin;$Msys\usr\bin;$env:SystemRoot\System32;$env:SystemRoot;$env:SystemRoot\System32\WindowsPowerShell\v1.0"
$Bash = Join-Path $Msys 'usr\bin\bash.exe'
function Invoke-Msys([string] $Command) {
    Invoke-Checked "MSYS2: $Command" { & $Bash --noprofile --norc -c "set -euo pipefail; $Command" }
}
function Unix([string] $Path) { return (& $Bash --noprofile --norc -c "cygpath -u '$Path'").Trim() }
Invoke-Msys "rm -f /var/lib/pacman/sync/*.db*; pacman -U --noconfirm --noprogressbar '$(Unix $Packages)'/*.pkg.tar.zst"

Write-Host '==> Copying the app'
$Copy = Join-Path $Work 'src'
robocopy $Source $Copy /MIR /NFL /NDL /NJH /NJS /NP /XD .git .lake build __pycache__ testdata | Out-Null
if ($LASTEXITCODE -ge 8) { throw "Copying failed ($LASTEXITCODE)" }
$global:LASTEXITCODE = 0

Write-Host '==> Tcl/Tk 9.0.4'
Invoke-Msys "JOBS=$Jobs bash '$(Unix $Copy)/SRC/packaging/windows/tcltk_windows.sh' '$(Unix (Find-Source 'tcl9*'))' '$(Unix (Find-Source 'tk9*'))' '$(Unix $Work)'"

Write-Host '==> Proofs, program and package'
$Zip = Join-Path $Out 'LeanNES-windows-x86_64.zip'
Push-Location $Copy
try {
    Invoke-Checked 'package.py' {
        & (Join-Path $Python 'python.exe') -X utf8 SRC\packaging\package.py --toolchain $Lean --tcltk (Join-Path $Work 'tcltk') `
            --sysroot (Join-Path $Msys 'clang64') --out $Zip
    }
} finally { Pop-Location }
Write-Host "SHA-256 $((Get-FileHash -Algorithm SHA256 -LiteralPath $Zip).Hash.ToLower())  $Zip"
