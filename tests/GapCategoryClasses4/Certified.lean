import GapCategoryClasses4.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCategoryClasses4.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCategoryClasses4 "article.tex" using GapCategoryClasses4.Proofs
