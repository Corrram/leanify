import GapAdjustedCounitTriangleValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAdjustedCounitTriangleValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAdjustedCounitTriangleValues "article.tex" using GapAdjustedCounitTriangleValues.Proofs
