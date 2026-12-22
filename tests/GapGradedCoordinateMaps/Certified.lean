import GapGradedCoordinateMaps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapGradedCoordinateMaps.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapGradedCoordinateMaps "article.tex" using GapGradedCoordinateMaps.Proofs
