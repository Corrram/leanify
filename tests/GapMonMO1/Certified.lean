import GapMonMO1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMonMO1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMonMO1 "article.tex" using GapMonMO1.Proofs
