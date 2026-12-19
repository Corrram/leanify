import GapOplaxFunctorStrongModificationVerticalCompositionValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapOplaxFunctorStrongModificationVerticalCompositionValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapOplaxFunctorStrongModificationVerticalCompositionValues "article.tex" using GapOplaxFunctorStrongModificationVerticalCompositionValues.Proofs
