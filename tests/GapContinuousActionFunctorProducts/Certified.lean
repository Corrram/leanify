import GapContinuousActionFunctorProducts.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapContinuousActionFunctorProducts.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapContinuousActionFunctorProducts "article.tex" using GapContinuousActionFunctorProducts.Proofs
