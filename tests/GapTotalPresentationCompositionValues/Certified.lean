import GapTotalPresentationCompositionValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapTotalPresentationCompositionValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapTotalPresentationCompositionValues "article.tex" using GapTotalPresentationCompositionValues.Proofs
