import GapConnectedCostructuredLimits.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapConnectedCostructuredLimits.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapConnectedCostructuredLimits "article.tex" using GapConnectedCostructuredLimits.Proofs
