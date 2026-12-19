import GapMultivariableLocalization.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMultivariableLocalization.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMultivariableLocalization "article.tex" using GapMultivariableLocalization.Proofs
