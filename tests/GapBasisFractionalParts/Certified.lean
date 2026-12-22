import GapBasisFractionalParts.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBasisFractionalParts.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBasisFractionalParts "article.tex" using GapBasisFractionalParts.Proofs
