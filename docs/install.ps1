# Installs Leanify on Windows, in PowerShell:
#
#     irm https://corrram.github.io/leanify/install.ps1 | iex
#
# 1. Lean's installer elan, if it is not there (%USERPROFILE%\.elan; it puts .elan\bin on the
#    PATH of the user). It installs no Lean version: the Lean project of an article names the
#    one it needs, and elan fetches it when the article is first certified.
# 2. The checker leanify.exe of the latest release in %USERPROFILE%\.elan\bin, beside lean and
#    lake (another folder: $env:LEANIFY_INSTALL_DIR, which is then put on the PATH of the user).
#
# Options, as environment variables:
#   $env:LEANIFY_VERSION = "v0.12.0"   a release other than the latest
#   $env:LEANIFY_INSTALL_DIR = "DIR"   the folder of the checker
#   $env:LEANIFY_NO_MODIFY_PATH = "1"  do not change the PATH of the user
#   $env:LEANIFY_NO_ELAN = "1"         do not install elan (the checker alone reads an article
#                                      and reports what it cannot read; Lean certifies it)
#
# The checker is one program; to remove it, delete it. `elan self uninstall` removes Lean.
# (in a script block: `irm | iex` runs in the session of the user, which keeps its own settings)
& {
  $ErrorActionPreference = "Stop"
  $ProgressPreference = "SilentlyContinue"

  $repo = "https://github.com/Corrram/leanify"
  function Say($text) { Write-Host "leanify: $text" }

  if (-not [Environment]::Is64BitOperatingSystem) { throw "leanify: there is a release for 64-bit Windows only" }
  $asset = "leanify-windows-x86_64.exe"

  # 1. elan
  $elanHome = if ($env:ELAN_HOME) { $env:ELAN_HOME } else { Join-Path $env:USERPROFILE ".elan" }
  $elanBin = Join-Path $elanHome "bin"
  if ((Get-Command elan -ErrorAction SilentlyContinue) -or (Test-Path (Join-Path $elanBin "elan.exe"))) {
    Say "Lean's installer elan is installed"
  } elseif ($env:LEANIFY_NO_ELAN -eq "1") {
    Say "elan is not installed (LEANIFY_NO_ELAN=1): the checker reads articles; certifying them needs Lean"
  } else {
    Say "installing Lean's installer elan (no Lean version yet: each article's project names its own)"
    $init = Join-Path ([IO.Path]::GetTempPath()) "elan-init.ps1"
    Invoke-WebRequest -UseBasicParsing "https://raw.githubusercontent.com/leanprover/elan/master/elan-init.ps1" -OutFile $init
    & powershell -NoProfile -ExecutionPolicy Bypass -File $init -NoPrompt 1 -DefaultToolchain none
    if ($LASTEXITCODE -ne 0) { throw "leanify: the installation of elan failed" }
    Remove-Item $init
  }

  # 2. the checker
  $dir = if ($env:LEANIFY_INSTALL_DIR) { $env:LEANIFY_INSTALL_DIR } elseif (Test-Path $elanBin) { $elanBin } else { Join-Path $env:LOCALAPPDATA "Programs\leanify" }
  New-Item -ItemType Directory -Force -Path $dir | Out-Null
  $url = if ($env:LEANIFY_VERSION) { "$repo/releases/download/$($env:LEANIFY_VERSION)/$asset" } else { "$repo/releases/latest/download/$asset" }
  Say "downloading $asset"
  $tmp = Join-Path ([IO.Path]::GetTempPath()) "leanify-download.exe"
  Invoke-WebRequest -UseBasicParsing $url -OutFile $tmp
  $version = & $tmp --version
  if ($LASTEXITCODE -ne 0) { throw "leanify: the downloaded checker does not run on this system" }
  $exe = Join-Path $dir "leanify.exe"
  Move-Item -Force $tmp $exe
  Say "installed $version in $dir"

  # The PATH of the user: elan's folder is on it once elan is installed; another folder is added.
  $userPath = [Environment]::GetEnvironmentVariable("Path", "User")
  $onUserPath = ($userPath -split ";") -contains $dir
  if (-not $onUserPath -and $dir -ne $elanBin -and $env:LEANIFY_NO_MODIFY_PATH -ne "1") {
    $newPath = if ($userPath) { "$userPath;$dir" } else { $dir }
    [Environment]::SetEnvironmentVariable("Path", $newPath, "User")
    Say "added $dir to the PATH of the user"
  }
  if (-not (($env:Path -split ";") -contains $dir)) {
    if ($onUserPath -or $dir -eq $elanBin -or $env:LEANIFY_NO_MODIFY_PATH -ne "1") {
      Say "open a new terminal (and restart your editor), so that they find leanify on the PATH"
    } else {
      Say "$dir is not on the PATH: add it, or call $(Join-Path $dir 'leanify.exe')"
    }
  }
  Say "next, in the folder of an article:"
  Say "  leanify check article.tex           what Leanify reads, and what it cannot"
  Say "or load the package (\usepackage{leanify}) and compile with shell escape"
  Say "(pdflatex -shell-escape article.tex, or the setting of your editor):"
  Say "https://corrram.github.io/leanify/quickstart/"
}
