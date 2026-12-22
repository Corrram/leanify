import GapOrderCategoryArrows.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapOrderCategoryArrows.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapOrderCategoryArrows "article.tex" using GapOrderCategoryArrows.Proofs
