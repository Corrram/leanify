import GapMonoidActionFunctorImages.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMonoidActionFunctorImages.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMonoidActionFunctorImages "article.tex" using GapMonoidActionFunctorImages.Proofs
