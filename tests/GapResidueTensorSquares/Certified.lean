import GapResidueTensorSquares.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapResidueTensorSquares.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapResidueTensorSquares "article.tex" using GapResidueTensorSquares.Proofs
