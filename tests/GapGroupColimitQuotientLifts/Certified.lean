import GapGroupColimitQuotientLifts.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapGroupColimitQuotientLifts.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapGroupColimitQuotientLifts "article.tex" using GapGroupColimitQuotientLifts.Proofs
