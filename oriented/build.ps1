param([Parameter(Mandatory=$true)][string]$LeanExe)
$ErrorActionPreference='Stop'
$LeanExe=(Resolve-Path -LiteralPath $LeanExe).Path
Push-Location (Join-Path $PSScriptRoot 'lean')
try {
  $env:LEAN_PATH=(Get-Location).Path
  $modules=@('SimonProbe','Dilation','Probe99Data','Oriented','OrientedStretch','Phase','FastScore','TwoCore','TwoDraft','Canonical','DataR6','OneLower','CertR6','TwoCert0','TwoCert1','TwoCert2','TwoCert3','TwoOpt','UnifiedR6')
  foreach($m in $modules){
    Write-Output "Building $m"
    & $LeanExe -DwarningAsError=true -o "$m.olean" "$m.lean"
    if($LASTEXITCODE -ne 0){throw "Failed $m, exit=$LASTEXITCODE"}
    Write-Output "$m completed (exit 0)"
  }
} finally {
  Pop-Location
}
