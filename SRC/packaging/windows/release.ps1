<#
nes-lean (the headless emulator `nes`) release for Windows x86_64, offline and reproducible.
  powershell -NoProfile -ExecutionPolicy Bypass -File SRC\packaging\windows\release.ps1 -Deps <dir> -Out <dir>
The same checks as the Linux and macOS builds. -Deps holds the Lean Windows release and the
embeddable Python named in veriapps-build.toml ([platform.windows-x86_64]); nothing else is
needed beyond Windows itself. SOURCE_DATE_EPOCH must be set. No ROM is built in or shipped.
#>
param(
    [Parameter(Mandatory = $true)] [string] $Deps,
    [Parameter(Mandatory = $true)] [string] $Out
)
$ErrorActionPreference = 'Stop'
$ProgressPreference = 'SilentlyContinue'
$Output = 'nes-lean-windows-x86_64.zip'
# Keep in sync with veriapps-build.toml.
$Pinned = @{
    'lean-4.36.0-windows.zip'        = '5af5f955df6cfe37082d71c56c7d47fe620faa9f59e14b917b43976c08dc676b'
    'python-3.12.10-embed-amd64.zip' = '4acbed6dd1c744b0376e3b1cf57ce906f9dc9e95e68824584c8099a63025a3c3'
}
$Root = (Resolve-Path (Join-Path (Split-Path -Parent $MyInvocation.MyCommand.Path) '..\..\..')).Path
$Project = Join-Path $Root 'SRC\LEAN'
$Deps = (Resolve-Path $Deps).Path
New-Item -ItemType Directory -Force $Out | Out-Null
$Out = (Resolve-Path $Out).Path
if (-not $env:SOURCE_DATE_EPOCH) { throw 'SOURCE_DATE_EPOCH must be set' }

# Native programs may write progress to stderr; only their exit status counts.
function Invoke-Checked([string] $What, [scriptblock] $Block) {
    $saved = $ErrorActionPreference
    $ErrorActionPreference = 'Continue'
    try { & $Block 2>&1 | ForEach-Object { "$_" } } finally { $ErrorActionPreference = $saved }
    if ($LASTEXITCODE -ne 0) { throw "$What failed with exit status $LASTEXITCODE" }
}

$Files = @{}
foreach ($name in $Pinned.Keys) {
    $path = Join-Path $Deps $name
    if ((Get-FileHash -Algorithm SHA256 -LiteralPath $path).Hash.ToLower() -ne $Pinned[$name]) { throw "wrong sha256: $name" }
    $Files[$name] = $path
}

# The tools go beside the source tree, in a folder this script makes and removes.
$Work = Join-Path $Root '.release-work'
if (Test-Path $Work) { Remove-Item -Recurse -Force $Work }
$Lean = Join-Path $Work 'lean'; $Python = Join-Path $Work 'python'; $Stage = Join-Path $Work 'dist\nes-lean'
New-Item -ItemType Directory -Force $Lean, $Python, (Join-Path $Stage 'bin') | Out-Null
$Tar = Join-Path $env:SystemRoot 'System32\tar.exe'
Invoke-Checked 'Lean unpack' { & $Tar -xf $Files['lean-4.36.0-windows.zip'] -C $Lean --strip-components=1 }
Invoke-Checked 'Python unpack' { & $Tar -xf $Files['python-3.12.10-embed-amd64.zip'] -C $Python }
$Py = Join-Path $Python 'python.exe'
Copy-Item $Py (Join-Path $Python 'python3.exe')   # the name the tests' PNG and WAV cross-checks call

# A fixed environment: nothing from the user leaks in.
$env:TZ = 'UTC'
$env:PATH = "$Lean\bin;$Python;$env:SystemRoot\System32;$env:SystemRoot"
foreach ($name in 'CFLAGS', 'CPPFLAGS', 'LDFLAGS', 'CC', 'CXX', 'LEAN_PATH', 'LEAN_SYSROOT', 'LEAN_CC', 'LAKE_HOME') {
    Remove-Item "Env:$name" -ErrorAction SilentlyContinue
}
$want = (Get-Content (Join-Path $Project 'lean-toolchain')).Trim() -replace '^.*:v', ''
if (-not ((& "$Lean\bin\lean.exe" --version) -like "*version $want,*")) { throw "the pinned Lean is not $want" }

# No sorry and no native_decide anywhere in the Lean sources (as in CI). The VeriApps Challenge
# (SPEC/Challenge.lean, SPEC/Challenge/) states its claims with sorry by design and is not part
# of any library; the sorry scan skips it.
$sources = foreach ($layer in 'CODE', 'SPEC', 'PROOF') { Get-ChildItem (Join-Path $Project $layer) -Recurse -File }
$challenge = [regex]::Escape((Join-Path $Project 'SPEC\Challenge')) + '(\.lean$|\\)'
if ($sources | Where-Object { $_.FullName -notmatch $challenge } | Select-String -CaseSensitive -SimpleMatch 'sorry') {
    throw "'sorry' found in the Lean sources"
}
if ($sources | Select-String -CaseSensitive '\bnative_decide\b') { throw "'native_decide' found in the Lean sources" }

Push-Location $Project
try {
    # Build CODE, SPEC and PROOF (every proof is checked) and the executable; fail on a sorry.
    $log = Invoke-Checked 'lake build' { lake build }
    $log
    if ($log -match "declaration uses 'sorry'") { throw 'sorry in the build' }
    Invoke-Checked 'lake build nes' { lake build nes }
    Invoke-Checked 'check_axioms.py' { & $Py -I -X utf8 ..\packaging\check_axioms.py ..\..\specs.csv NesProofs PROOF.NesProofs }
    # The test driver (also the axiom check of Test/Axioms.lean). Suites whose third-party data is
    # not in the repository report "skipped" offline; CI runs them.
    Invoke-Checked 'lake test' { lake test }
} finally { Pop-Location }

# Stage and pack.
Copy-Item (Join-Path $Project '.lake\build\bin\nes.exe') (Join-Path $Stage 'bin')
Copy-Item (Join-Path $Root 'LICENSE') $Stage
Copy-Item (Join-Path $Root 'SRC\packaging\windows\README.txt') $Stage
Invoke-Checked 'pack_zip.py' { & $Py -I -X utf8 (Join-Path $Root 'SRC\packaging\pack_zip.py') $Stage (Join-Path $Out $Output) }
Remove-Item -Recurse -Force $Work
"$((Get-FileHash -Algorithm SHA256 (Join-Path $Out $Output)).Hash.ToLower())  $Output"
