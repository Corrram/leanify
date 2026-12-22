import GapQuiverJC1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapQuiverJC1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapQuiverJC1 "article.tex" using GapQuiverJC1.Proofs
