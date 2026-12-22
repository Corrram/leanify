import GapYonedaCollectionNaturality.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapYonedaCollectionNaturality.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapYonedaCollectionNaturality "article.tex" using GapYonedaCollectionNaturality.Proofs
