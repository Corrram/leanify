import GapLimitPresentationSelection.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLimitPresentationSelection.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLimitPresentationSelection "article.tex" using GapLimitPresentationSelection.Proofs
