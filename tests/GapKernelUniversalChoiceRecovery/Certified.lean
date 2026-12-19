import GapKernelUniversalChoiceRecovery.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapKernelUniversalChoiceRecovery.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapKernelUniversalChoiceRecovery "article.tex" using GapKernelUniversalChoiceRecovery.Proofs
