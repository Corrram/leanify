import GapCategoryClasses62.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCategoryClasses62.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCategoryClasses62 "article.tex" using GapCategoryClasses62.Proofs
