import GapCokernelUniversalChoiceRecovery.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCokernelUniversalChoiceRecovery.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCokernelUniversalChoiceRecovery "article.tex" using GapCokernelUniversalChoiceRecovery.Proofs
