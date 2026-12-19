import GapInitialConstantFunctorArrows.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapInitialConstantFunctorArrows.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapInitialConstantFunctorArrows "article.tex" using GapInitialConstantFunctorArrows.Proofs
