import GapCoyonedaTransformationEvaluations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoyonedaTransformationEvaluations.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoyonedaTransformationEvaluations "article.tex" using GapCoyonedaTransformationEvaluations.Proofs
