import GapYonedaPairingComponentRecoveries.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapYonedaPairingComponentRecoveries.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapYonedaPairingComponentRecoveries "article.tex" using GapYonedaPairingComponentRecoveries.Proofs
