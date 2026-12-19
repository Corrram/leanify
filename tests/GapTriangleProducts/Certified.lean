import GapTriangleProducts.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapTriangleProducts.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapTriangleProducts "article.tex" using GapTriangleProducts.Proofs
