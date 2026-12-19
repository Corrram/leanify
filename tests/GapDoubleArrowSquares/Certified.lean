import GapDoubleArrowSquares.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDoubleArrowSquares.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDoubleArrowSquares "article.tex" using GapDoubleArrowSquares.Proofs
