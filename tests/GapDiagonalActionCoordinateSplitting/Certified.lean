import GapDiagonalActionCoordinateSplitting.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDiagonalActionCoordinateSplitting.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDiagonalActionCoordinateSplitting "article.tex" using GapDiagonalActionCoordinateSplitting.Proofs
