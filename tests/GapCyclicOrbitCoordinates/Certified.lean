import GapCyclicOrbitCoordinates.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCyclicOrbitCoordinates.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCyclicOrbitCoordinates "article.tex" using GapCyclicOrbitCoordinates.Proofs
