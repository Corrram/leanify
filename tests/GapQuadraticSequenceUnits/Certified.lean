import GapQuadraticSequenceUnits.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapQuadraticSequenceUnits.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapQuadraticSequenceUnits "article.tex" using GapQuadraticSequenceUnits.Proofs
