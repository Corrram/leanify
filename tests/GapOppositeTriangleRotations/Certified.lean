import GapOppositeTriangleRotations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapOppositeTriangleRotations.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapOppositeTriangleRotations "article.tex" using GapOppositeTriangleRotations.Proofs
