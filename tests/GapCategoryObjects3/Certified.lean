import GapCategoryObjects3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCategoryObjects3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCategoryObjects3 "article.tex" using GapCategoryObjects3.Proofs
