import GapHypercoverMatchingLifts.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapHypercoverMatchingLifts.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapHypercoverMatchingLifts "article.tex" using GapHypercoverMatchingLifts.Proofs
