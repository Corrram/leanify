import GapJacobianAdditionScaleValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapJacobianAdditionScaleValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapJacobianAdditionScaleValues "article.tex" using GapJacobianAdditionScaleValues.Proofs
