import GapFunctorPairEvaluation.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFunctorPairEvaluation.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFunctorPairEvaluation "article.tex" using GapFunctorPairEvaluation.Proofs
