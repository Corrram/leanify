import GapInternalMonoidCounitCarriers.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapInternalMonoidCounitCarriers.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapInternalMonoidCounitCarriers "article.tex" using GapInternalMonoidCounitCarriers.Proofs
