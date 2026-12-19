import GapSquareOppositeInverseValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSquareOppositeInverseValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSquareOppositeInverseValues "article.tex" using GapSquareOppositeInverseValues.Proofs
