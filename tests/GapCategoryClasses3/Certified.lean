import GapCategoryClasses3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCategoryClasses3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCategoryClasses3 "article.tex" using GapCategoryClasses3.Proofs
