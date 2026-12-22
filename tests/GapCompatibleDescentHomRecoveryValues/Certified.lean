import GapCompatibleDescentHomRecoveryValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCompatibleDescentHomRecoveryValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCompatibleDescentHomRecoveryValues "article.tex" using GapCompatibleDescentHomRecoveryValues.Proofs
