param(
    [ValidateSet('Setup', 'Build', 'A1', 'Package', 'Shell')]
    [string]$Action = 'A1'
)

$ErrorActionPreference = 'Stop'
$labRoot = $PSScriptRoot
$labImage = 'sa-lab-env'

if ($Action -eq 'Setup') {
    & docker build --tag $labImage $labRoot
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}

if ($Action -eq 'Package') {
    & python "$labRoot/handout/script/package.py"
    exit $LASTEXITCODE
}

$labArguments = @(
    'run', '--rm',
    '--mount', "type=bind,source=$labRoot,target=/workspace",
    '--mount', 'type=volume,source=sa-lab-gradle-cache,target=/opt/gradle-cache',
    '--workdir', '/workspace/handout'
)
if ($Action -eq 'Shell') { $labArguments += '-it' }
$labArguments += $labImage
switch ($Action) {
    'Setup' { $labArguments += @('sh', '-c', 'java -version && python3 --version && make --version') }
    'Build' { $labArguments += @('make', 'build', 'GRADLE=sh ./gradlew --no-daemon') }
    'A1' { $labArguments += @('make', 'a1') }
    'Shell' { $labArguments += 'bash' }
}
& docker @labArguments
exit $LASTEXITCODE
