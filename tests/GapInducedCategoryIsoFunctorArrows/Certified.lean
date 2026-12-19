import GapInducedCategoryIsoFunctorArrows.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapInducedCategoryIsoFunctorArrows.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapInducedCategoryIsoFunctorArrows "article.tex" using GapInducedCategoryIsoFunctorArrows.Proofs
