import GapTensorRepresentationCoordinates.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapTensorRepresentationCoordinates.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapTensorRepresentationCoordinates "article.tex" using GapTensorRepresentationCoordinates.Proofs
