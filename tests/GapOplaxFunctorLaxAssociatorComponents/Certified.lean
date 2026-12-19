import GapOplaxFunctorLaxAssociatorComponents.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapOplaxFunctorLaxAssociatorComponents.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapOplaxFunctorLaxAssociatorComponents "article.tex" using GapOplaxFunctorLaxAssociatorComponents.Proofs
