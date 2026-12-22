import GapDiagonalActionSingleValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDiagonalActionSingleValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDiagonalActionSingleValues "article.tex" using GapDiagonalActionSingleValues.Proofs
