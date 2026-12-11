import GapCategoryClasses5.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCategoryClasses5.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCategoryClasses5 "article.tex" using GapCategoryClasses5.Proofs
