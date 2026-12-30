#!/usr/bin/env bash
# The checks of the repository, as CI runs them: `bash scripts/ci.sh` (all of them), or one
# part: `prepare`, `checker`, `build`, `quick`, `focus DIR...`, `models`, `checks`, `proofs`, `audit`, `reader`, `clean`. `bash scripts/ci.sh update`
# rewrites the expected outputs (review the diff before committing it). `SHARD=K/N bash
# scripts/ci.sh audit` audits one part of the articles (CI runs the parts in jobs side by
# side); `audit-list` names them. `AUDIT_SAMPLE=N` audits the examples and every N-th test
# article alone (CI on a pull request; on `main`, every night and on demand, all of them),
# without the articles whose audit needs more memory than one audit may have (`AUDIT_MEM_GB`,
# from `tests/audit-costs.txt`). `AUDIT_MINUTES=M` starts no audit after M minutes, and
# `AUDIT_COSTS=FILE` writes the time and memory of each audit to FILE. An audit that is
# stopped for its memory is named and left to a larger machine; `AUDIT_ALL=1` makes it fail.
# `BUILD_SAMPLE=N` builds every N-th article of the Mathlib ledger (`tests/Gap*`) and every
# other article (CI on a pull request; on `main` and on demand, all of them). `BUILD_SHARD=K/N`
# builds one part of these, and `CERT_CACHE=DIR` leaves out the certificates that passed before
# with the same sources (`clean` records them in DIR). `build-select` prints what is left to build,
# and `BUILD_LIST=FILE` has `build-plan` and `build` take that list. `build-plan` prints the job numbers for the same selection.
#
# What is checked is read from the repository, so that a new test needs no change here and
# none in `.github/workflows/lean.yml`, which only calls this script:
#
# * every `[[lean_lib]]` of `lakefile.toml` is built (the certificates of the articles);
# * every `check.txt` (and `NAME.check.txt`) in `examples/` and `tests/` is the expected
#   output of `leanify check` on `article.tex` (on `NAME.tex`) in its folder, with the
#   options in `check.args` (`NAME.check.args`) next to it;
# * every article with a `Compiled.lean` is audited by the kernel.
set -euo pipefail
cd "$(dirname "$0")/.."

LEANIFY=.lake/build/bin/leanify
GLOSSARY=.lake/build/bin/glossary
# (on Windows, Python starts the checker only by its absolute path with its extension)
[ -f "$LEANIFY.exe" ] && LEANIFY=$(cygpath -m "$PWD/$LEANIFY.exe")
PYTHON=${PYTHON:-python3}
TMP=${RUNNER_TEMP:-$(mktemp -d)}
unset LEANIFY_PR_SCOPE
if [ -n "${LEANIFY_PR_BASE:-}" ]; then
  export LEANIFY_PR_SCOPE="$TMP/pr-scope"
  "$PYTHON" scripts/ci_scope.py "$LEANIFY_PR_BASE" > "$LEANIFY_PR_SCOPE"
  echo "Pull request scope: $(head -1 "$LEANIFY_PR_SCOPE"), $(($(wc -l < "$LEANIFY_PR_SCOPE") - 1)) changed ledger articles" >&2
fi

group() { if [ -n "${GITHUB_ACTIONS:-}" ]; then echo "::group::$1"; else echo "== $1"; fi; }
endgroup() { if [ -n "${GITHUB_ACTIONS:-}" ]; then echo "::endgroup::"; fi; }
fail() { echo "FAILED: $1" >&2; exit 1; }
# The articles are independent of one another: JOBS of them at a time (JOBS=1: one by one).
JOBS=${JOBS:-$(nproc 2>/dev/null || echo 2)}
# On Windows, more than about twenty Lean processes at a time fail to read their imports
# (`failed to read file … .olean`, or Lean exits with code 3221226505): each holds Mathlib
# in memory of its own. Lake starts one for every thread, so the threads are limited there.
if [ -z "${LEAN_NUM_THREADS:-}" ] && [ -n "${WINDIR:-}" ] && [ "$JOBS" -gt 20 ]; then export LEAN_NUM_THREADS=20; fi
# `throttle` before each background job keeps at most JOBS of them running.
throttle() { while [ "$(jobs -rp | wc -l)" -ge "$JOBS" ]; do wait -n || true; done; }

# What the audit of each article costs, as measured: `tests/audit-costs.txt`, one line
# `ARTICLE SECONDS PEAK_MB` per article (`bash scripts/ci.sh audit` prints the cost of every
# audit and, with AUDIT_COSTS=FILE, writes these lines; CI keeps them as an artifact of the
# audit jobs). An article without a line is estimated: one of the field `types` (each type
# that it binds is read at every entry written for every type) as the median of those that are
# measured, any other by its length. An audit that needs more than the runner has is stopped
# (`audit_one`), so an estimate that is too low costs time and not the runner.
COSTS=tests/audit-costs.txt
# `SECONDS PEAK_MB ARTICLE`, one line for each article of the input
costs() {
  local list; list=$(cat)
  [ -n "$list" ] || return 0
  # Thousands of article paths exceed command line limits on Windows.
  { { echo "$list"; awk '/^[^#]/ && NF >= 3 {print $1}' "$COSTS" 2>/dev/null; } |
      sed 's|/[^/]*$|/Compiled.lean|' | sort -u | xargs -s 12000 grep -l 'Fields\.select \[.*"types"' 2>/dev/null |
      sed 's|Compiled\.lean$|article.tex|; s|^|heavy |' || true
    echo "$list" | xargs -s 12000 wc -c | awk '$2 != "total" {print "size", $2, $1}'
    for a in $list; do echo "article $a"; done
  } | awk -v costs="$COSTS" '
    BEGIN {
      while ((getline l < costs) > 0) { split(l, f, " "); if (f[1] !~ /^#/ && f[3] != "") { t[f[1]] = f[2]; m[f[1]] = f[3] } }
    }
    function median(v, n,   i, j, x) {
      for (i = 2; i <= n; i++) { x = v[i]; for (j = i - 1; j >= 1 && v[j] > x; j--) v[j + 1] = v[j]; v[j + 1] = x }
      return v[int((n + 1) / 2)]
    }
    $1 == "heavy" { isHeavy[$2] = 1; if ($2 in t) { n++; ht[n] = t[$2] + 0; hm[n] = m[$2] + 0 }; next }
    !planned { planned = 1; if (n) { typT = median(ht, n); typM = median(hm, n) } else { typT = 600; typM = 6144 } }
    $1 == "size" { size[$2] = $3; next }
    { a = $2
      if (a in t) print t[a], m[a], a
      else if (a in isHeavy) print typT, typM, a
      else print int(size[a] / 50) + 60, 4096, a }'
}

# One part of the articles for a job that runs beside others: `SHARD=2/9` is the second of
# nine parts of about the same cost (the audit of an article does not depend on the others).
# The input is from the costliest article to the cheapest, each goes to the part that costs
# the least so far.
shard() {
  if [ -z "${SHARD:-}" ]; then cat; return; fi
  local k=${SHARD%/*} n=${SHARD#*/}
  { [ "$k" -ge 1 ] && [ "$k" -le "$n" ]; } 2>/dev/null || fail "SHARD is K/N with 1 <= K <= N, not '$SHARD'"
  costs | awk -v k="$k" -v n="$n" '
    { best = 1; for (i = 2; i <= n; i++) if (sum[i] < sum[best]) best = i
      sum[best] += $1; if (best == k) print $3 }'
}

# A sample of the articles for a quick audit: with `AUDIT_SAMPLE=N`, the examples and every
# N-th of the others (of the list from the costliest to the cheapest, so of every cost).
# Left out are the articles whose audit needs more memory than one audit may have here
# (`AUDIT_MEM_GB`, see `audit`): they are named, and the full audit runs them.
sample() {
  local n=${AUDIT_SAMPLE:-}
  if [ -z "$n" ] || [ "$n" -le 1 ] 2>/dev/null; then cat; return; fi
  costs | awk -v n="$n" -v scope="${LEANIFY_PR_SCOPE:-}" -v limit="$(( ${AUDIT_MEM_GB:-$(audit_mem_gb)} * 1024 ))" '
    BEGIN { if (scope != "") { getline mode < scope; while ((getline name < scope) > 0) changed[name]=1 } }
    $3 ~ /^examples\// { print $3; next }
    { i++; split($3, path, "/")
      if (!(path[2] in changed) && ((mode == "local" && path[2] ~ /^Gap/) || i % n != 1)) next
      if ($2 > limit) { printf "left to the full audit: %s (about %d GB)\n", $3, ($2 + 1023) / 1024 > "/dev/stderr"; next }
      print $3 }'
}

libraries() { awk '/^\[\[lean_lib\]\]/{lib=1; next} lib && /^name *=/{gsub(/[" ]/,"",$0); sub(/^name=/,"",$0); if ($0 !~ /^Leanify(Base|Vocabulary|Native)?$/) print $0; lib=0}' lakefile.toml; }
articles() { local f; for f in examples/*/Compiled.lean tests/*/Compiled.lean; do echo "${f%/*}/article.tex"; done; }
# The articles from the costliest audit to the cheapest (`costs`): the parts of the audit
# (`shard`) then take about the same time, and the long audits start first.
articles_by_cost() { articles | costs | sort -k1,1nr -k3,3 | cut -d' ' -f3; }

# The memory of this machine in GB, and the memory that one audit may have: all of it, less
# 2 GB for the system and Lake (with 1 GB, two audits at their limit took a hosted runner of
# 15 GB out of memory, and the job lost its runner), shared by the audits that run at a time
# (AUDIT_JOBS, else one for every 7 GB).
mem_gb() { awk '/MemTotal/ {print int($2 / 1048576)}' /proc/meminfo 2>/dev/null || echo 8; }
audit_jobs() {
  local byMem=$(( $(mem_gb) / 7 )); [ "$byMem" -ge 1 ] || byMem=1
  echo "${AUDIT_JOBS:-$(( JOBS < byMem ? JOBS : byMem ))}"
}
audit_mem_gb() { local g=$(( ($(mem_gb) - 2) / $(audit_jobs) )); [ "$g" -ge 1 ] || g=1; echo "$g"; }

# The audit of one article, with its log in $2: its time and the peak memory of its processes
# go to $2.cost. Where the processes can be watched (Linux), an audit that needs more than
# AUDIT_MEM_GB is stopped with a message, so that the machine does not run out of memory
# (a hosted runner that swaps loses its connection: the job fails with exit code 143 and no
# message of its own). Such an audit has not failed: the kernel refuted nothing, the machine
# is too small for it. It is marked $2.toobig, not $2.failed (see `audit`).
#
# The memory of the audit's own processes is not all that it takes, and it can grow faster
# than it is read: a job on a hosted runner ended with exit code 143 three minutes in, with
# both audits under their limit. So an audit that has more than half of its limit is also
# stopped when the machine has less than AUDIT_FREE_MB (1024) of memory left; that is not
# remembered in the cache, since the other audit may have been the cause. Its name is printed when it starts, so that the log
# of a job that is killed says which audits were running. With $3, the file of the audit in
# the cache, the outcome is recorded at once ($3: passed, $3.overN: stopped at N GB), so
# that a job that is killed later keeps it.
audit_one() {
  local a=$1 log=$2 mark=${3:-} start=$SECONDS peak=0 rss free pid limit=$(( ${AUDIT_MEM_GB:-8} * 1048576 ))
  echo "started: $a"
  if [ "$(uname -s)" = Linux ] && command -v setsid > /dev/null; then
    # (`-w`: waits for the audit, also where setsid has to start it as a new process)
    setsid -w "$LEANIFY" audit "$a" --local-native > "$log" 2>&1 &
    pid=$!
    while kill -0 "$pid" 2> /dev/null; do
      # (`|| true`: an audit that has just ended has no processes, `ps` fails, and with
      # `pipefail` this function would end here, before it marks a failed audit)
      rss=$({ ps -o rss= --sid "$pid" 2> /dev/null || true; } | awk '{s += $1} END {print s + 0}')
      [ "$rss" -le "$peak" ] || peak=$rss
      free=$(awk '/MemAvailable/ {print int($2 / 1024)}' /proc/meminfo 2> /dev/null); free=${free:-1000000}
      if [ "$rss" -gt "$limit" ] || { [ "$free" -lt "${AUDIT_FREE_MB:-1024}" ] && [ "$rss" -gt $((limit / 2)) ]; }; then
        kill -9 -- "-$pid" 2> /dev/null || true
        if [ "$rss" -gt "$limit" ]; then
          echo "leanify audit: stopped after $((SECONDS - start)) s: it needs more than ${AUDIT_MEM_GB} GB of memory" >> "$log"
        else
          echo "leanify audit: stopped after $((SECONDS - start)) s at $((rss / 1024)) MB: the machine has $free MB of memory left" >> "$log"
          touch "$log.lowmem"
        fi
        touch "$log.toobig"
        break
      fi
      sleep 1
    done
    wait "$pid" 2> /dev/null || [ -e "$log.toobig" ] || touch "$log.failed"
  else
    "$LEANIFY" audit "$a" > "$log" 2>&1 || touch "$log.failed"
  fi
  echo "$a $((SECONDS - start)) $((peak / 1024))" > "$log.cost"
  if [ -n "$mark" ]; then
    mkdir -p "$(dirname "$mark")"
    if [ -e "$log.lowmem" ]; then :
    elif [ -e "$log.toobig" ]; then echo "$a" > "$mark.over${AUDIT_MEM_GB:-8}"
    elif [ ! -e "$log.failed" ]; then echo "$a" > "$mark"; fi
  fi
}

# The key of the audit of each article of the part: a hash of everything the audit reads,
# which is the article, its `Compiled.lean`, the sources of the compiler, the vocabulary of
# the article (as a value: see below), the checker's own source, and the pins of Lean and of
# the packages. One line per article: `KEY ARTICLE` (`scripts/ci.sh audit-keys` prints them).
audit_keys() {
  local paths
  paths=$(mktemp "$TMP/keys.XXXXXX")
  cat > "$paths"
  "$PYTHON" - "$LEANIFY" "$paths" <<'PY'
import hashlib, os, re, subprocess, sys
# The key of the audit of an article: what the audit reads. The kernel evaluates the compiler
# (`Leanify/*.lean`) on the article with its vocabulary, and the library enters through that
# vocabulary alone, a value. So for an article whose vocabulary is `Leanify.Fields.select
# [...]` (or the core), the key has the sources of the compiler and a hash of that value
# (`leanify vocab-hash`), not the sources of the library: a change of one field of the
# library runs the audits of the articles that read it again, and no others. For any other
# vocabulary, or without the checker, the key has every source that the compiled file
# imports, as before.
from functools import lru_cache
leanify = sys.argv[1]
with open(sys.argv[2], encoding="utf-8") as file:
    articles = file.read().splitlines()
@lru_cache(maxsize=512)
def source(path):
    with open(path, 'rb') as file:
        return file.read()
@lru_cache(maxsize=512)
def dependencies(path):
    return re.findall(r'^import\s+(Leanify(?:\.\w+)*)', source(path).decode('utf-8'), re.M)
def imports(path, seen, library=True):
    for module in dependencies(path):
        f = module.replace('.', '/') + '.lean'
        if not library and f.startswith('Leanify/Library/'): continue
        if f not in seen and os.path.exists(f):
            seen.add(f); imports(f, seen, library)
def fields(compiled):
    """The fields of `Leanify.Fields.select [...]` if that is the article's vocabulary
    ('core' for none), or None."""
    text = open(compiled, encoding='utf-8').read()
    cmd = re.search(r'^#leanify_article\s+\S+\s+"[^"]*"\s+"[^"]*"(?:\s+with\s+(\S+))?\s*$', text, re.M)
    if not cmd: return None
    if cmd.group(1) is None: return 'core'
    name = cmd.group(1).split('.')[-1]
    d = re.search(r'^def\s+\S*\b' + re.escape(name) + r'\s*:\s*Leanify\.Vocab\s*:=\s*Leanify\.Fields\.select\s*\[([^\]]*)\]\s*$'
                  r'(?=\n\s*\n|\n[A-Za-z#/@]|\Z)', text, re.M)
    if not d: return None
    fs = [f.strip().strip('"') for f in d.group(1).split(',') if f.strip()]
    return ','.join(fs) if fs and all(re.fullmatch(r'[a-z]+', f) for f in fs) else ('core' if not fs else None)
lists = {a: fields(os.path.join(os.path.dirname(a), 'Compiled.lean')) for a in articles}
hashes = {}
wanted = sorted({l for l in lists.values() if l})
if wanted and os.path.exists(leanify):
    try:
        out = subprocess.run([leanify, 'vocab-hash'] + wanted, capture_output=True, text=True, timeout=600)
        if out.returncode == 0:
            for line in out.stdout.splitlines():
                h, l = line.split(' ', 1); hashes[l] = h
    except Exception:
        pass
for a in articles:
    compiled = os.path.join(os.path.dirname(a), 'Compiled.lean')
    vocab = hashes.get(lists[a]) if lists[a] else None
    seen = set(); imports(compiled, seen, library=vocab is None)
    # (the vocabulary as a checked literal, which `leanify audit` imports)
    if lists[a] == 'types': seen.add('LeanifyAudited/Types.lean')
    h = hashlib.sha256()
    for f in ['lean-toolchain', 'lake-manifest.json', 'LeanifyCli.lean', a, compiled] + sorted(seen):
        h.update(f.encode() + b'\0' + source(f) + b'\0')
    if vocab is not None: h.update(b'vocabulary\0' + vocab.encode() + b'\0')
    print(h.hexdigest(), a)
PY
}
# The libraries that `build` builds: all of them, or with `BUILD_SAMPLE=N` every N-th of the
# articles of the Mathlib ledger (`Gap*`, the most of them and the slowest) and all others.
build_sample() {
  local n=${BUILD_SAMPLE:-}
  if [ -z "$n" ] || [ "$n" -le 1 ] 2>/dev/null; then cat; return; fi
  awk -v n="$n" -v scope="${LEANIFY_PR_SCOPE:-}" '
    BEGIN { if (scope != "") { getline mode < scope; while ((getline name < scope) > 0) changed[name]=1 } }
    /^Gap/ { i++; if (($0 in changed) || (mode != "local" && i % n == 1)) print; next }
    { print }'
}

# What the build jobs share: the list in BUILD_LIST (`build-select` wrote it, in one job, so
# that every part is a part of the same list), or the selection of the repository.
build_list() { if [ -n "${BUILD_LIST:-}" ]; then tr -d '\r' < "$BUILD_LIST"; else libraries | build_sample; fi; }

# The certificates that did not pass before with the same sources (scripts/certificate_cache.py).
build_select() {
  if [ -z "${CERT_CACHE:-}" ]; then build_list; return; fi
  build_list > "$TMP/selected"
  "$PYTHON" scripts/certificate_cache.py select "$CERT_CACHE" < "$TMP/selected" | tr -d '\r'
}

# Cold jobs must fit a hosted runner's time limit even when a large PR
# selects the entire ledger. Changing the job count never changes the sample.
build_plan() {
  build_list | awk 'END {
    n = int((NR + 255) / 256)
    if (n < 2) n = 2
    if (n > 256) n = 256
    printf "[1"
    for (i = 2; i <= n; i++) printf ",%d", i
    print "]"
  }'
}

# One part of the libraries for a build job that runs beside others: with `BUILD_SHARD=K/N`,
# every N-th, from the K-th on (in the order of the lakefile, so that the articles of one kind,
# `Type*`, `Gap*`, go to every part).
build_shard() {
  if [ -z "${BUILD_SHARD:-}" ]; then cat; return; fi
  local k=${BUILD_SHARD%/*} n=${BUILD_SHARD#*/}
  { [ "$k" -ge 1 ] && [ "$k" -le "$n" ]; } 2>/dev/null || fail "BUILD_SHARD is K/N with 1 <= K <= N, not '$BUILD_SHARD'"
  awk -v k="$k" -v n="$n" '(NR - 1) % n == k - 1'
}

# The two libraries of the checker list their modules in `lakefile.toml` (the modules that
# import no Mathlib are compiled to native code, which Lean loads to build an article):
# `scripts/lake_libs.py` writes the lists, and a list that is not current fails here.
checker_libs() { "$PYTHON" scripts/lake_libs.py || fail "the libraries of the checker in lakefile.toml are not current"; }

# On a cold runner the large types tables can overlap with both C builds
# of Elab. Finish the tables first, and limit native compilation separately.
prepare() {
  checker_libs
  local -a measure=()
  if [ -x /usr/bin/time ] && [ "$(uname -s)" = Linux ]; then
    measure=(/usr/bin/time -v)
    df -h .
    free -h
  fi
  group "Build the types vocabulary in isolation"
  LEAN_NUM_THREADS=1 "${measure[@]}" lake build Leanify.Library.Types
  endgroup
  group "Build the shared compiler and command line tools"
  LEAN_NUM_THREADS=2 "${measure[@]}" lake build LeanifyNative:shared leanify glossary
  endgroup
}

# The checker and the glossary alone (what `checks` needs).
checker() {
  checker_libs
  group "Build the checker and the glossary"
  lake build leanify glossary
  endgroup
}

build() {
  checker_libs
  build_list | build_shard > "$TMP/build-libraries"
  # In Actions the kernel checks this library in a dedicated job. Keep it
  # in local builds, but never overlap it with certificate elaboration.
  if grep -qx LeanifyAudited "$TMP/build-libraries"; then
    if [ "${AUDIT_SEPARATE:-}" != 1 ]; then audit_prepare; fi
    awk '$0 != "LeanifyAudited"' "$TMP/build-libraries" > "$TMP/certificates"
    mv "$TMP/certificates" "$TMP/build-libraries"
  fi
  # A certificate that passed with the same sources is not built again: with CERT_CACHE set to
  # a folder, `clean` records there what was built (scripts/certificate_cache.py).
  if [ -n "${CERT_CACHE:-}" ]; then
    "$PYTHON" scripts/certificate_cache.py select "$CERT_CACHE" < "$TMP/build-libraries" | tr -d '\r' > "$TMP/certificates"
    mv "$TMP/certificates" "$TMP/build-libraries"
  fi
  # Audit jobs only need the libraries without Mathlib. Keep the complete Mathlib library
  # in the certificate build, once across all shards.
  if [[ "${BUILD_SHARD:-1/1}" == 1/* ]]; then
    group "Build the Mathlib meanings and tactics"
    lake build Leanify
    endgroup
  fi
  # Most of the time of a small certificate is the import of Mathlib, four times. The articles
  # of the ledger are certified sixteen in one Lean process, by the same commands and against
  # the same reports; Lake builds the others, and every article whose pack did not pass
  # (scripts/certify_packs.py). CERT_PACKS is the number of these processes, 0 for none.
  if [ "${CERT_PACKS:-2}" != 0 ]; then
    group "Certify the articles of the ledger, many in one Lean process"
    "$PYTHON" scripts/certify_packs.py --jobs "${CERT_PACKS:-2}" < "$TMP/build-libraries" | tr -d '\r' > "$TMP/certificates"
    mv "$TMP/certificates" "$TMP/build-libraries"
    endgroup
  fi
  group "Build the checker, the glossary and the certificates of the articles"
  # The full target list can exceed the Windows command line limit.
  if [ -n "${WINDIR:-}" ]; then
    xargs -s 12000 lake build leanify glossary < "$TMP/build-libraries"
  else
    xargs -n 128 lake build leanify glossary < "$TMP/build-libraries"
  fi
  endgroup
}

# The fast part, for work on the reader: the checker and the glossary are built, every
# article is read as its expected output says, and the certificates are built of the
# articles in `examples/` and `tests/` that differ from `BASE` (default: the upstream
# branch) only. A change of the reader that leaves every expected output as it is changes
# no certificate's statements; the full run (`all`) still builds them all.
quick() {
  checker
  checks
  local base=${BASE:-'@{upstream}'}
  if [ -z "${BASE:-}" ] && ! git rev-parse --verify "$base" >/dev/null 2>&1; then base=HEAD; fi
  libraries > "$TMP/libraries"
  { git diff --name-only "$base" -- examples tests
    git ls-files --others --exclude-standard -- examples tests
  } | cut -d/ -f2 | sort -u | awk 'NR==FNR {lib[$0]=1; next} $0 in lib' "$TMP/libraries" - > "$TMP/changed"
  if [ -s "$TMP/changed" ]; then
    group "Build the certificates of the changed articles"
    xargs -s 12000 lake build < "$TMP/changed"
    endgroup
  fi
}

comparisons() {
  group "The articles are read as their expected outputs say"
  local jobs="${READING_JOBS:-$JOBS}"
  local flags=()
  if [ -z "${READING_JOBS:-}" ] && [ "$jobs" -gt 6 ]; then jobs=6; fi
  if [ "${UPDATE:-}" = 1 ]; then flags+=(--update); fi
  "$PYTHON" scripts/check_readings.py --checker "$LEANIFY" --jobs "$jobs" "${flags[@]}" ||
    fail "an article is not read as its check.txt says (bash scripts/ci.sh update rewrites them)"
  endgroup

  group "Compare each article with the bundles that include its fields"
  $PYTHON tests/bundles.py $LEANIFY > "$TMP/bundles.txt" || { grep -v "^ok" "$TMP/bundles.txt"; fail "a bundle reads a test article differently"; }
  tail -1 "$TMP/bundles.txt"
  endgroup

  # Every 25th sentence, and in each of the six jobs of CI (`READING_SHARD=K/6`) from another one on. WORDING_SAMPLE=1 takes
  # all of them, in two to three hours with 28 checkers side by side. `update` records the numbers of all six samples.
  group "Generated sentences are read as their words say"
  local every="${WORDING_SAMPLE:-25}" parts="${READING_SHARD:-1/1}" part
  parts="${parts%/*}"
  if [ "${UPDATE:-}" = 1 ]; then parts="1 2 3 4 5 6"; fi
  if [ "$every" = 1 ]; then parts=1; fi
  for part in $parts; do
    "$PYTHON" scripts/check_wordings.py --checker "$LEANIFY" --jobs "$jobs" --sample "$part/$every" "${flags[@]}" ||
      fail "a generated sentence is misread, or fewer of them are read than before (scripts/check_wordings.py)"
  done
  endgroup
}

checks() {
  group "The kernel checks the constructor index"
  LEAN_PATH=.lake/build/lib/lean lean -DwarningAsError=true tests/PairIndex.lean
  endgroup

  if [ "${COMPARISONS_SEPARATE:-}" != 1 ]; then comparisons; fi

  group "The example articles are read without a finding"
  $LEANIFY check examples/Means/article.tex --claims --prose > "$TMP/means.check.txt" || fail "examples/Means has a finding"
  $LEANIFY check tests/TailDependence/article.tex --vocab unitsquare --claims --prose > "$TMP/tail.check.txt" ||
    fail "tests/TailDependence has a finding"
  endgroup

  group "An article in several files is one article"
  $LEANIFY flatten tests/Inputs/article.tex "$TMP/flat.tex"
  $LEANIFY check "$TMP/flat.tex" > "$TMP/flat.check.txt" || true
  grep -q "2 definitions, 5 claims" "$TMP/flat.check.txt" || fail "the flattened article"
  endgroup

  group "An article in no Lean project gets one from the check, once, in the folder lean"
  local leanify="$PWD/$LEANIFY" lone
  case $LEANIFY in /* | ?:*) leanify=$LEANIFY ;; esac
  lone="$(mktemp -d "$TMP/lone.XXXXXX")"
  mkdir "$lone/my-note" "$lone/plain"
  cp examples/Means/article.tex "$lone/my-note/note.tex"
  cp examples/Means/article.tex "$lone/plain/note.tex"
  (cd "$lone/my-note" && "$leanify" tex note.tex > note.leanify.log) || fail "leanify tex outside a Lean project"
  for f in lakefile.toml lean-toolchain .gitignore; do
    [ -f "$lone/my-note/lean/$f" ] || fail "leanify tex: lean/$f was not written"
  done
  grep -q '^name = "mynote"' "$lone/my-note/lean/lakefile.toml" || fail "the name of the new project"
  grep -q '^name = "leanify"' "$lone/my-note/lean/lakefile.toml" || fail "the new project does not require Leanify"
  diff --strip-trailing-cr lean-toolchain "$lone/my-note/lean/lean-toolchain" ||
    fail "the new project has another Lean version than the checker"
  grep -q "made the Lean project" "$lone/my-note/note.leanify.out" || fail "the package is not told of the new project"
  # (the Lean files of the article are written with its first certificate, not by the check)
  [ -z "$(find "$lone/my-note/lean" -name '*.lean')" ] || fail "the check wrote Lean files of the article"
  (cd "$lone/my-note" && "$leanify" tex note.tex > note.leanify.log) || fail "the second check"
  if grep -q "made the Lean project" "$lone/my-note/note.leanify.out"; then fail "the project is made a second time"; fi
  (cd "$lone/my-note" && "$leanify" init note.tex > "$TMP/lone.init.txt") || fail "leanify init in the new project"
  grep -q '^#leanify_article MyNote "../../note.tex"' "$lone/my-note/lean/MyNote/Compiled.lean" ||
    fail "the Lean files of the article are not in the new project"
  grep -q '^name = "MyNote"' "$lone/my-note/lean/lakefile.toml" ||
    fail "the library of the article is not in the lakefile of the new project"
  # (the certificate has the fields that the preamble names)
  mkdir "$lone/fields"
  sed 's/\\usepackage{leanify}/\\usepackage[vocab={calculus,numbers}]{leanify}/' tests/Default/article.tex > "$lone/fields/note.tex"
  (cd "$lone/fields" && "$leanify" init note.tex > "$TMP/fields.init.txt") || fail "leanify init with fields in the preamble"
  grep -qF 'Leanify.Fields.select ["calculus", "numbers"]' "$lone/fields/lean/Fields/Compiled.lean" ||
    fail "leanify init did not take the fields of the preamble"
  (cd "$lone/plain" && "$leanify" tex note.tex --no-project > note.leanify.log) || fail "leanify tex --no-project"
  [ ! -e "$lone/plain/lean" ] || fail "--no-project made a project"
  endgroup

  group "An article that names no field is read with every field; one with a certificate, with its fields"
  cp tests/Default/article.tex "$TMP/default.tex"
  $LEANIFY check "$TMP/default.tex" > "$TMP/default.txt" || fail "an article without fields is not read with all of them"
  grep -q "all: 9 compiled, 0 failed" "$TMP/default.txt" || fail "the default vocabulary"
  $LEANIFY check "$TMP/default.tex" --vocab core > "$TMP/default.txt" && fail "vocab=core read the words of fields" || true
  # (an article about copulas is read with the bundle where `[0,1]` is a type of its own)
  sed 's/^Let \$p\$ be a real number with .*/Let $C$ be a copula and let $u,v\\in[0,1]$. Then $C(u,v)\\le u$./' \
    tests/Default/article.tex > "$TMP/copula.tex"
  $LEANIFY check "$TMP/copula.tex" --claims > "$TMP/default.txt" || true
  grep -qF 'x\in [0,1]\to [0,1]\to \mathbb{R}' "$TMP/default.txt" || fail "an article about copulas is not read with vocab=math"
  # (tests/Notation has a certificate with the core alone: `[0,1]` is not a type there)
  $LEANIFY check tests/Notation/article.tex --claims > "$TMP/default.txt" || true
  grep -qF 'claim 26: \int_{0}^{1}x' "$TMP/default.txt" || fail "an article with a certificate is not read with its fields"
  endgroup

  group "The fields that an article needs are found by trying them"
  $LEANIFY fields tests/Graphs/article.tex --vocab core > "$TMP/fields.txt" || fail "leanify fields"
  # (the count grows with the article: any number of further sentences)
  grep -q "^  graphs: [0-9][0-9]* more sentences" "$TMP/fields.txt" || { cat "$TMP/fields.txt"; fail "tests/Graphs: the field graphs is not suggested"; }
  $LEANIFY fields tests/Graphs/article.tex > "$TMP/fields.txt" || fail "leanify fields"
  grep -q "with vocab=graphs" "$TMP/fields.txt" || fail "tests/Graphs: the field of the preamble is not read"
  grep -q "no other field of the vocabulary reads more" "$TMP/fields.txt" || fail "tests/Graphs: a further field is suggested"
  endgroup

  $PYTHON tests/author_workflow.py $LEANIFY || fail "author workflow"

  group "A bundle of fields reads an article as its fields do"
  "$GLOSSARY" --bundles || fail "glossary --bundles failed (see output above)"
  $LEANIFY fields tests/Information/article.tex --vocab core > "$TMP/fields.txt" || fail "leanify fields"
  grep -q "the bundle probability has distributions, information" "$TMP/fields.txt" || fail "tests/Information: the bundle is not named"
  endgroup

  group "The readings write each notion by a name of its own, with all of its arguments"
  "$GLOSSARY" --names || fail "glossary --names failed (see output above)"
  endgroup

  group "The glossary of the vocabulary is up to date"
  "$GLOSSARY" > "$TMP/glossary.md"
  if [ "${UPDATE:-}" = 1 ]; then cp "$TMP/glossary.md" docs/glossary.md; echo "wrote docs/glossary.md"
  else diff docs/glossary.md "$TMP/glossary.md" || fail "docs/glossary.md (lake exe glossary > docs/glossary.md)"; fi
  endgroup

  group "The check of the Lean meanings of the vocabulary is up to date"
  "$GLOSSARY" --models > "$TMP/models.lean"
  if [ "${UPDATE:-}" = 1 ]; then cp "$TMP/models.lean" tests/ModelsCheck/Check.lean; echo "wrote tests/ModelsCheck/Check.lean"
  else diff tests/ModelsCheck/Check.lean "$TMP/models.lean" > /dev/null ||
    fail "tests/ModelsCheck/Check.lean (lake exe glossary --models > tests/ModelsCheck/Check.lean)"; fi
  endgroup

  group "A suggested rewrite of an unread sentence is kept only if the check reads it"
  cp examples/Demo/draft.tex "$TMP/draft.tex"
  $PYTHON scripts/leanify_suggest.py "$TMP/draft.tex" --hook "$PYTHON tests/suggest_hook.py" \
    --leanify $LEANIFY > "$TMP/suggest.txt"
  grep -q "kept 1 of 1 suggestions" "$TMP/suggest.txt" || fail "the suggestion was not kept"
  grep -q "reads as: " "$TMP/suggest.txt" || fail "the suggestion has no reading"
  endgroup

  # (a measured number is written as `{TIMES}` until it is known; `\emph{NAME}` is LaTeX)
  group "No placeholder is left in the documentation"
  if grep -nE '(^|[^A-Za-z])\{[A-Z]{4,}\}' AGENTS.md README.md docs/*.md; then fail "write the text in the place of these placeholders"; fi
  endgroup
}

proofs() {
  group "Every claim of the examples is verified"
  for a in examples/Demo examples/Means tests/TailDependence tests/Colorings; do
    $PYTHON scripts/leanify_diagnostics.py $a/article.leanify.json --strict --verified
  done
  endgroup

  group "Proof steps are closed by the standard tactic, and no statement is empty"
  for a in tests/Arguments; do
    $PYTHON scripts/leanify_diagnostics.py $a/article.leanify.json --verified --standard --satisfiable > "$TMP/standard.txt"
    if grep -q "standard tactic does not close\|not shown to hold together" "$TMP/standard.txt"; then
      cat "$TMP/standard.txt"; fail "$a: a step is not standard, or hypotheses are not shown to hold together"; fi
  done
  # (the hypotheses of the copula example are met by the independence copula)
  $PYTHON scripts/leanify_diagnostics.py tests/TailDependence/article.leanify.json --satisfiable > "$TMP/tail.txt"
  if grep -q "not shown to hold together" "$TMP/tail.txt"; then cat "$TMP/tail.txt"; fail "tests/TailDependence: hypotheses"; fi
  # (the printed proofs of the arXiv example are read only in part; its claims are all verified, under hypotheses that hold together)
  $PYTHON scripts/leanify_diagnostics.py examples/SemiCutting/article.leanify.json --verified --satisfiable > "$TMP/semi.txt" ||
    { cat "$TMP/semi.txt"; fail "examples/SemiCutting: a claim is not verified"; }
  if grep -q "not shown to hold together" "$TMP/semi.txt"; then cat "$TMP/semi.txt"; fail "examples/SemiCutting: hypotheses"; fi
  # (a step that needs more than the standard tactic is reported as such)
  $PYTHON scripts/leanify_diagnostics.py examples/Means/article.leanify.json --standard > "$TMP/means.txt"
  grep -q "proof step (claim 1) is derived in the text, but the standard tactic does not close it" "$TMP/means.txt" ||
    fail "examples/Means: the step that is not standard is not reported"
  endgroup

  group "A definition without a proof that it is well defined is assumed to be, and named"
  grep -q '"Assumed.Assumed.wellDefined0"' tests/Assumed/article.leanify.json ||
    fail "tests/Assumed: the assumed definition is not among the axioms of the report"
  grep -q '"status": *"\(text\|companion\)"' tests/Assumed/article.leanify.json ||
    fail "tests/Assumed: the claim about the assumed definition is not verified"
  endgroup

  group "Quoted results are assumptions, and the claims resting on them say so"
  $PYTHON scripts/leanify_diagnostics.py tests/Undefined/article.leanify.json --prose --verified > "$TMP/undefined.txt"
  grep -q "statement (claim 0) is quoted from the literature: the article assumes it" "$TMP/undefined.txt" ||
    fail "tests/Undefined: the quoted statement"
  grep -q "claim 5 derived from its citations, given the quoted claims 0, 1" "$TMP/undefined.txt" ||
    fail "tests/Undefined: the claim that rests on the quoted statements"
  grep -q '"Undefined.Quoted.claim0"' tests/Undefined/article.leanify.json ||
    fail "tests/Undefined: the quoted statement is not among the axioms of the report"
  endgroup

  group "A verified claim after a sentence that is not read is verified as read"
  $PYTHON scripts/leanify_diagnostics.py tests/Context/article.leanify.json --verified > "$TMP/context.txt" 2> "$TMP/context.err"
  grep -q "proof step (claim 7) is verified as read, after a sentence that Leanify does not read (line 45)" "$TMP/context.txt" ||
    fail "tests/Context: the conclusion under the supposition that an unread sentence ends"
  if grep -q "claim \(8\|9\|10\)) is verified as read" "$TMP/context.txt"; then
    fail "tests/Context: a claim of the proof that is read completely is reported"; fi
  grep -q "4 of the verified after a sentence that is not read" "$TMP/context.err" || fail "tests/Context: the count"
  grep -q '^\\leanifycontext{4}$' tests/Context/article.leanify.tex || fail "tests/Context: the record of the status file"
  grep -q '^\\leanifysummary{11}{7}{5}' tests/Context/article.leanify.tex ||
    fail "tests/Context: the summary counts the claims that are verified as read among the verified"
  endgroup

  group "The refuted theorem is reported false, and the claims resting on it unverified"
  if $PYTHON scripts/leanify_diagnostics.py tests/Refuted/article.leanify.json > "$TMP/refuted.txt"; then
    fail "tests/Refuted: no error reported"; fi
  grep -q "error: statement (claim 2) is false as stated" "$TMP/refuted.txt" || fail "tests/Refuted: the false statement"
  grep -q "(claim 5) compiled but not verified: it rests on claim 2, which is refuted" "$TMP/refuted.txt" ||
    fail "tests/Refuted: the claim that rests on it"
  # (in the words of the author: the values at which it fails, and what to do first)
  if $PYTHON scripts/leanify_status.py tests/Refuted/article.tex > "$TMP/status.txt"; then
    fail "tests/Refuted: the status says that nothing is left to do"; fi
  grep -q "the statement is false as Leanify reads it: it fails at x = 1" "$TMP/status.txt" ||
    fail "tests/Refuted: the status does not name the values at which the theorem fails"
  grep -q "it uses claim 2, which is false as read. Correct that one first" "$TMP/status.txt" ||
    fail "tests/Refuted: the status of the claims that rest on the false theorem"
  $PYTHON scripts/leanify_status.py examples/Demo/article.tex > "$TMP/status.txt" ||
    { cat "$TMP/status.txt"; fail "examples/Demo: the status of a certified article lists something to do"; }
  grep -q "Nothing is left to do" "$TMP/status.txt" || fail "examples/Demo: the status"
  $PYTHON - <<'PY' || fail "tests/Refuted: a step justified by companionK is reported as companion"
import json, sys
c = json.load(open("tests/Refuted/article.leanify.json"))["claims"][3]
sys.exit(0 if c["status"] == "companion" and c["justification"].endswith("companion3") else 1)
PY
  endgroup
}

audit_prepare() {
  echo "Checking the shared types vocabulary with the kernel"
  local -a measure=()
  if [ -x /usr/bin/time ] && [ "$(uname -s)" = Linux ]; then
    measure=(/usr/bin/time -v)
    df -h .
    free -h
  fi
  LEAN_NUM_THREADS=1 "${measure[@]}" lake build LeanifyAudited ||
    fail "the vocabulary of the field types was not checked"
}

audit() {
  group "The kernel evaluates the compiler on the articles (the audit)"
  local out="$TMP/audit" bad=0 a
  rm -rf "$out"; mkdir -p "$out"
  # The kernel's memory grows with the work of one step (about 150 MB a second; most for the
  # field `types`): no more audits at a time than the memory holds at 7 GB each, and each may
  # have its share of the memory (AUDIT_JOBS and AUDIT_MEM_GB set them; see `audit_one`).
  local jobs; jobs=$(audit_jobs)
  local JOBS=$jobs
  local AUDIT_MEM_GB=${AUDIT_MEM_GB:-$(audit_mem_gb)}
  echo "audits at a time: $JOBS, each with up to $AUDIT_MEM_GB GB (memory: $(mem_gb) GB)"
  # An audit that passed is not run again while nothing that it reads has changed: with
  # AUDIT_CACHE set to a folder, a file named by the key of the audit (`audit_keys`) records
  # that it passed. A failed audit records nothing. With AUDIT_MINUTES, no audit is started
  # after so many minutes: the job ends in its time, keeps what passed, and the next run
  # audits the rest.
  #
  # An audit that needs more memory than one audit may have here is stopped (`audit_one`).
  # That is not a failure of the article: it is left to a machine with more memory, named in
  # the summary, and the file KEY.overN of the cache (N the GB it had) keeps the next run from
  # starting it again for half a minute each, as long as its sources and N stay the same.
  # With AUDIT_ALL=1, on a machine that is meant to hold every audit, it fails the audit.
  local list key skipped=0 left=0 big=0 deadline=$(( SECONDS + ${AUDIT_MINUTES:-100000} * 60 ))
  echo "Computing audit keys"
  list=$(articles_by_cost | sample | shard | audit_keys | tr -d '\r')  # (Python on Windows ends lines with \r\n)
  # The audits of the articles of the field `types` import its vocabulary as a literal that the
  # kernel has checked (`LeanifyAudited`): it is built once, before them, and not by the first
  # of them under its limit of memory.
  if "$PYTHON" -c 'import pathlib, sys
for a in sys.stdin:
    if a.strip() and "Leanify.Fields.select [\"types\"]" in pathlib.Path(a.strip()).with_name("Compiled.lean").read_text(encoding="utf-8"):
        sys.exit(0)
sys.exit(1)' <<< "$(cut -d' ' -f2 <<< "$list")"; then
    audit_prepare
  fi
  while read -r key a; do
    [ -n "$a" ] || continue
    if [ -n "${AUDIT_CACHE:-}" ] && [ -e "$AUDIT_CACHE/$key" ]; then skipped=$((skipped + 1)); continue; fi
    if [ -n "${AUDIT_CACHE:-}" ] && [ -z "${AUDIT_ALL:-}" ] && [ -e "$AUDIT_CACHE/$key.over$AUDIT_MEM_GB" ]; then
      big=$((big + 1)); echo "left to a machine with more memory, as before: $a (more than $AUDIT_MEM_GB GB)"; continue
    fi
    throttle
    if [ "$SECONDS" -ge "$deadline" ]; then left=$((left + 1)); echo "not started, out of time: $a"; continue; fi
    audit_one "$a" "$out/${a//\//_}" "${AUDIT_CACHE:+$AUDIT_CACHE/$key}" &
  done <<< "$list"
  wait || true
  [ -z "${AUDIT_CACHE:-}" ] || mkdir -p "$AUDIT_CACHE"
  while read -r key a; do
    [ -n "$a" ] || continue
    local log="$out/${a//\//_}" cost=""
    [ ! -e "$log.cost" ] || cost=$(awk '{ if ($3 > 0) printf "%d s, %.1f GB", $2, $3 / 1024; else printf "%d s", $2 }' "$log.cost")
    if [ -e "$log.failed" ]; then tail -20 "$log"; echo "FAILED: the audit of $a ($cost)" >&2; bad=1
    elif [ -e "$log.toobig" ]; then
      big=$((big + 1))
      if [ -e "$log.lowmem" ]; then echo "left to a machine with more memory: $a (stopped at $cost; the machine was out of memory)"
      else echo "left to a machine with more memory: $a (stopped at $cost; more than $AUDIT_MEM_GB GB)"; fi
    elif [ -e "$log" ]; then
      echo "ok   $a ($cost)"
    fi
    # (with the memory only where it was measured)
    if [ -n "${AUDIT_COSTS:-}" ] && [ -e "$log.cost" ]; then awk '$3 > 0' "$log.cost" >> "$AUDIT_COSTS"; fi
  done <<< "$list"
  echo "audits skipped, passed before with the same sources: $skipped"
  [ "$left" = 0 ] || echo "audits left for the next run (AUDIT_MINUTES=${AUDIT_MINUTES:-}): $left"
  if [ "$big" != 0 ]; then
    echo "audits not run, they need more than $AUDIT_MEM_GB GB each: $big"
    # (in the summary of the run: these articles are not audited by this job)
    [ -z "${GITHUB_ACTIONS:-}" ] || echo "::warning title=Audits left to a machine with more memory::$big articles of this part need more than $AUDIT_MEM_GB GB each and were not audited here (the repository variable AUDIT_RUNNER names a larger runner)."
  fi
  [ $bad = 0 ] || fail "the kernel did not confirm the compilation of an article"
  [ "$big" = 0 ] || [ -z "${AUDIT_ALL:-}" ] || fail "$big audits need more than $AUDIT_MEM_GB GB each, and AUDIT_ALL asks for every audit"
  endgroup
}

reader() {
  group "Reader tests"
  npm test
  endgroup
}

clean() {
  group "Reports and dependency pins are up to date"
  # (an article whose report the build changed is not recorded, and the others are)
  if [ -n "${CERT_CACHE:-}" ]; then "$PYTHON" scripts/certificate_cache.py record "$CERT_CACHE"; fi
  git diff --exit-code -- lean-toolchain lakefile.toml lake-manifest.json examples tests ||
    fail "the build changed a committed report or pin: commit the new files"
  endgroup
}

# The Mathlib side of the vocabulary alone: every Lean declaration that a field names has
# the type the field gives its constant (`tests/ModelsCheck/Check.lean`, generated). It is
# part of `build`; alone, it does not build the certificates of the articles.
models() {
  group "The Lean meanings of the vocabulary have the types the vocabulary gives them"
  lake build ModelsCheck
  endgroup
}

case "${1:-all}" in
  prepare) prepare;;
  build) build;;
  build-plan) build_plan;;
  build-select) build_select;;
  build-list) build_list | build_shard;;
  models) models;;
  checks) checks;;
  comparisons) comparisons;;
  audit-prepare) audit_prepare;;
  proofs) proofs;;
  audit) audit;;
  audit-list) articles_by_cost | sample | shard;;
  audit-keys) articles_by_cost | sample | shard | audit_keys;;
  reader) reader;;
  clean) clean;;
  focus)
    shift
    [ "$#" -gt 0 ] || fail "give at least one test or example directory"
    lake build leanify
    "$PYTHON" scripts/check_readings.py --checker "$LEANIFY" "$@";;
  quick) quick;;
  # (with the checker of the sources as they are: an older one writes its own readings)
  checker) checker;;
  update) checker; UPDATE=1 checks;;
  all) build; checks; proofs; audit; reader; clean;;
  *) echo "usage: bash scripts/ci.sh [prepare|checker|build|build-select|build-plan|build-list|quick|focus DIR...|models|checks|comparisons|proofs|audit-prepare|audit|reader|clean|update|all]" >&2; exit 2;;
esac
