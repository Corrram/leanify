import GapStarCentroidMaps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapStarCentroidMaps.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapStarCentroidMaps "article.tex" using GapStarCentroidMaps.Proofs
