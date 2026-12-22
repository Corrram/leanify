import GapInternalAlgebraIsoLifts.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapInternalAlgebraIsoLifts.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapInternalAlgebraIsoLifts "article.tex" using GapInternalAlgebraIsoLifts.Proofs
