#!/bin/sh
# Installs Leanify on macOS and Linux:
#
#     curl -fsSL https://corrram.github.io/leanify/install.sh | sh
#
# 1. Lean's installer elan, if it is not there (`~/.elan`; it puts `~/.elan/bin` on the PATH
#    of new terminals). It installs no Lean version: the Lean project of an article names
#    the one it needs, and elan fetches it when the article is first certified.
# 2. The checker `leanify` of the latest release, for this system, in `~/.elan/bin`, beside
#    `lean` and `lake` (another folder: LEANIFY_INSTALL_DIR).
#
# Options, as environment variables:
#   LEANIFY_VERSION=v0.12.0      a release other than the latest
#   LEANIFY_INSTALL_DIR=DIR      the folder of the checker (it should be on the PATH)
#   LEANIFY_NO_ELAN=1            do not install elan (the checker alone reads an article
#                                and reports what it cannot read; Lean certifies it)
#
# The checker is one program; to remove it, delete it. `elan self uninstall` removes Lean.
set -eu

repo="https://github.com/Corrram/leanify"
say() { printf 'leanify: %s\n' "$*"; }
die() { printf 'leanify: %s\n' "$*" >&2; exit 1; }

# (curl or wget, whichever there is)
fetch() {
  if command -v curl > /dev/null 2>&1; then curl -fsSL "$1" -o "$2"
  elif command -v wget > /dev/null 2>&1; then wget -q "$1" -O "$2"
  else die "neither curl nor wget is installed"; fi
}

# The release file for this system.
os=$(uname -s)
arch=$(uname -m)
case "$os" in
  Darwin)
    # (a terminal under Rosetta reports x86_64 on Apple silicon)
    if [ "$(sysctl -n sysctl.proc_translated 2> /dev/null || echo 0)" = 1 ]; then arch=arm64; fi
    case "$arch" in
      arm64) asset=leanify-macos-arm64 ;;
      x86_64) asset=leanify-macos-x86_64 ;;
      *) die "no release of Leanify for macOS on $arch" ;;
    esac ;;
  Linux)
    case "$arch" in
      x86_64 | amd64) asset=leanify-linux-x86_64 ;;
      *) die "no release of Leanify for Linux on $arch: build it from the repository ($repo), \`lake build leanify\`" ;;
    esac ;;
  *) die "this script is for macOS and Linux; on Windows run in PowerShell: irm https://corrram.github.io/leanify/install.ps1 | iex" ;;
esac

# 1. elan
elan_bin="${ELAN_HOME:-$HOME/.elan}/bin"
new_elan=0
if command -v elan > /dev/null 2>&1 || [ -x "$elan_bin/elan" ]; then
  say "Lean's installer elan is installed"
elif [ "${LEANIFY_NO_ELAN:-}" = 1 ]; then
  say "elan is not installed (LEANIFY_NO_ELAN=1): the checker reads articles; certifying them needs Lean"
else
  say "installing Lean's installer elan (no Lean version yet: each article's project names its own)"
  tmp=$(mktemp -d)
  fetch https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh "$tmp/elan-init.sh"
  sh "$tmp/elan-init.sh" -y --default-toolchain none
  rm -rf "$tmp"
  new_elan=1
fi

# 2. the checker
if [ -n "${LEANIFY_INSTALL_DIR:-}" ]; then dir=$LEANIFY_INSTALL_DIR
elif [ -d "$elan_bin" ]; then dir=$elan_bin
else dir="$HOME/.local/bin"; fi
mkdir -p "$dir"
if [ -n "${LEANIFY_VERSION:-}" ]; then url="$repo/releases/download/$LEANIFY_VERSION/$asset"
else url="$repo/releases/latest/download/$asset"; fi
say "downloading $asset"
tmp=$(mktemp)
fetch "$url" "$tmp" || {
  # (the releases before 0.12.0 have no checker for Intel Macs)
  [ "$asset" = leanify-macos-x86_64 ] && die "this release has no checker for Intel Macs: build it from the repository ($repo), \`lake build leanify\`"
  die "could not download $url"
}
chmod 755 "$tmp"
# (a file that a browser downloads is quarantined on macOS, and Gatekeeper refuses to run the
# program; one that curl or wget downloads is not, but a copy may have been)
if [ "$os" = Darwin ]; then xattr -d com.apple.quarantine "$tmp" 2> /dev/null || true; fi
"$tmp" --version > /dev/null 2>&1 || die "the downloaded checker does not run on this system ($asset)"
mv -f "$tmp" "$dir/leanify"
say "installed $("$dir/leanify" --version) in $dir"

# What to do next.
case ":$PATH:" in
  *":$dir:"*) on_path=1 ;;
  *) on_path=0 ;;
esac
if [ "$on_path" = 0 ] && [ "$dir" = "$elan_bin" ] && [ "$new_elan" = 1 ]; then
  say "open a new terminal: elan has put $dir on its PATH"
elif [ "$on_path" = 0 ]; then
  case "${SHELL:-}" in
    */zsh) profile="~/.zprofile" ;;
    */bash) profile="~/.bashrc" ;;
    *) profile="~/.profile" ;;
  esac
  say "$dir is not on the PATH: add it, e.g. echo 'export PATH=\"$dir:\$PATH\"' >> $profile"
fi
cat << EOF
leanify: next, in the folder of an article:
leanify:   leanify check article.tex           what Leanify reads, and what it cannot
leanify: or load the package (\usepackage{leanify}) and compile with shell escape
leanify: (pdflatex -shell-escape article.tex, or the setting of your editor):
leanify: https://corrram.github.io/leanify/quickstart/
EOF
