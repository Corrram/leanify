import GapReversingQuiverPaths.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapReversingQuiverPaths.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapReversingQuiverPaths "article.tex" using GapReversingQuiverPaths.Proofs
