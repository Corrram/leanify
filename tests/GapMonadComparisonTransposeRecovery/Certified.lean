import GapMonadComparisonTransposeRecovery.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMonadComparisonTransposeRecovery.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMonadComparisonTransposeRecovery "article.tex" using GapMonadComparisonTransposeRecovery.Proofs
