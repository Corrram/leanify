import GapAdjoinedEndpointFunctorValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAdjoinedEndpointFunctorValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAdjoinedEndpointFunctorValues "article.tex" using GapAdjoinedEndpointFunctorValues.Proofs
