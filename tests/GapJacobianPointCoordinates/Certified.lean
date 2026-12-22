import GapJacobianPointCoordinates.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapJacobianPointCoordinates.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapJacobianPointCoordinates "article.tex" using GapJacobianPointCoordinates.Proofs
