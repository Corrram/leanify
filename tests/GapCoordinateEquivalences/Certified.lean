import GapCoordinateEquivalences.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoordinateEquivalences.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoordinateEquivalences "article.tex" using GapCoordinateEquivalences.Proofs
