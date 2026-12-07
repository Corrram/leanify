import GapCategoryClasses2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCategoryClasses2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCategoryClasses2 "article.tex" using GapCategoryClasses2.Proofs
