import GapDependentSumCofanRecovery.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDependentSumCofanRecovery.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDependentSumCofanRecovery "article.tex" using GapDependentSumCofanRecovery.Proofs
