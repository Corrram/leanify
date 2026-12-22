import GapYonedaCollectionTransport.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapYonedaCollectionTransport.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapYonedaCollectionTransport "article.tex" using GapYonedaCollectionTransport.Proofs
