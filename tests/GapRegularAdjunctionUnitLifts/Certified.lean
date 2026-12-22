import GapRegularAdjunctionUnitLifts.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRegularAdjunctionUnitLifts.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRegularAdjunctionUnitLifts "article.tex" using GapRegularAdjunctionUnitLifts.Proofs
