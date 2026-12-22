import GapFanOppositeLegRecovery.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFanOppositeLegRecovery.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFanOppositeLegRecovery "article.tex" using GapFanOppositeLegRecovery.Proofs
