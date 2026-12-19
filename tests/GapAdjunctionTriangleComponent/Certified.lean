import GapAdjunctionTriangleComponent.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAdjunctionTriangleComponent.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAdjunctionTriangleComponent "article.tex" using GapAdjunctionTriangleComponent.Proofs
