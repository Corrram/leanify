import GapMonMO2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMonMO2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMonMO2 "article.tex" using GapMonMO2.Proofs
