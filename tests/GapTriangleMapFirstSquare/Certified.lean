import GapTriangleMapFirstSquare.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapTriangleMapFirstSquare.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapTriangleMapFirstSquare "article.tex" using GapTriangleMapFirstSquare.Proofs
