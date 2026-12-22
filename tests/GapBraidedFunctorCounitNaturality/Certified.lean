import GapBraidedFunctorCounitNaturality.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBraidedFunctorCounitNaturality.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBraidedFunctorCounitNaturality "article.tex" using GapBraidedFunctorCounitNaturality.Proofs
