import GapOppositeTriangleCompatibility.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapOppositeTriangleCompatibility.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapOppositeTriangleCompatibility "article.tex" using GapOppositeTriangleCompatibility.Proofs
