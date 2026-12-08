import GapCategoryClasses61.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCategoryClasses61.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCategoryClasses61 "article.tex" using GapCategoryClasses61.Proofs
