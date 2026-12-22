import GapStrictObjectImageFunctor.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapStrictObjectImageFunctor.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapStrictObjectImageFunctor "article.tex" using GapStrictObjectImageFunctor.Proofs
