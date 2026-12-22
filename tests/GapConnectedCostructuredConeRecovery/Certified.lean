import GapConnectedCostructuredConeRecovery.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapConnectedCostructuredConeRecovery.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapConnectedCostructuredConeRecovery "article.tex" using GapConnectedCostructuredConeRecovery.Proofs
