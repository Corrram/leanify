import GapYonedaCollectionProjection.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapYonedaCollectionProjection.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapYonedaCollectionProjection "article.tex" using GapYonedaCollectionProjection.Proofs
