import GapTerminalReflectionRecovery.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapTerminalReflectionRecovery.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapTerminalReflectionRecovery "article.tex" using GapTerminalReflectionRecovery.Proofs
