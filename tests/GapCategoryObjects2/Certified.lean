import GapCategoryObjects2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCategoryObjects2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCategoryObjects2 "article.tex" using GapCategoryObjects2.Proofs
