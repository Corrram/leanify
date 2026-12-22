import GapOplaxFunctorLaxModificationSquare.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapOplaxFunctorLaxModificationSquare.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapOplaxFunctorLaxModificationSquare "article.tex" using GapOplaxFunctorLaxModificationSquare.Proofs
