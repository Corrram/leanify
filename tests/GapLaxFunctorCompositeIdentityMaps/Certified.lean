import GapLaxFunctorCompositeIdentityMaps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLaxFunctorCompositeIdentityMaps.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLaxFunctorCompositeIdentityMaps "article.tex" using GapLaxFunctorCompositeIdentityMaps.Proofs
