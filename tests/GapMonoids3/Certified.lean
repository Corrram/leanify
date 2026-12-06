import GapMonoids3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMonoids3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMonoids3 "article.tex" using GapMonoids3.Proofs
