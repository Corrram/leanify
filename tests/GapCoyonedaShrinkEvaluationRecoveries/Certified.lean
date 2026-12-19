import GapCoyonedaShrinkEvaluationRecoveries.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoyonedaShrinkEvaluationRecoveries.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoyonedaShrinkEvaluationRecoveries "article.tex" using GapCoyonedaShrinkEvaluationRecoveries.Proofs
