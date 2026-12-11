import GapCategoryObjects4.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCategoryObjects4.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCategoryObjects4 "article.tex" using GapCategoryObjects4.Proofs
