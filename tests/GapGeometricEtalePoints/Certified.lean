import GapGeometricEtalePoints.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapGeometricEtalePoints.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapGeometricEtalePoints "article.tex" using GapGeometricEtalePoints.Proofs
