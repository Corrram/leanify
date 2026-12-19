import GapMonFunctorArrowEvaluation.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMonFunctorArrowEvaluation.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMonFunctorArrowEvaluation "article.tex" using GapMonFunctorArrowEvaluation.Proofs
