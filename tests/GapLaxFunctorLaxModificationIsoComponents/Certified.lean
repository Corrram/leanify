import GapLaxFunctorLaxModificationIsoComponents.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLaxFunctorLaxModificationIsoComponents.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLaxFunctorLaxModificationIsoComponents "article.tex" using GapLaxFunctorLaxModificationIsoComponents.Proofs
