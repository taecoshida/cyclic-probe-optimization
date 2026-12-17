param([string]$Lean='lean')
$ErrorActionPreference='Stop'
$src=(Resolve-Path './lean').Path
$target=Join-Path (Get-Location) 'clean-build'
New-Item -ItemType Directory -Force $target | Out-Null
$env:LEAN_PATH=$target
$mods=@('SimonProbe','Dilation','Phase','Canonical','Arithmetic','DataDefs','CertDefs','DataProof','CertTable','Conditional','Complete')
foreach($m in $mods) {
  $file=Join-Path $src "$m.lean"
  $obj=Join-Path $target "$m.olean"
  Write-Output "Building $m"
  Push-Location $src
  try { & $Lean -DwarningAsError=true -o $obj $file; if($LASTEXITCODE -ne 0) { throw "Lean failed: $m" } }
  finally { Pop-Location }
}

