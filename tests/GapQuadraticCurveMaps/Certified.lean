import GapQuadraticCurveMaps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapQuadraticCurveMaps.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapQuadraticCurveMaps "article.tex" using GapQuadraticCurveMaps.Proofs
