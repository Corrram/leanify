import GapBoxCoordinatesData.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBoxCoordinatesData.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBoxCoordinatesData "article.tex" using GapBoxCoordinatesData.Proofs
