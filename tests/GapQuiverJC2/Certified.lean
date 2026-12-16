import GapQuiverJC2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapQuiverJC2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapQuiverJC2 "article.tex" using GapQuiverJC2.Proofs
