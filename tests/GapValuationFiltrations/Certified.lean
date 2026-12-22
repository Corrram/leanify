import GapValuationFiltrations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapValuationFiltrations.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapValuationFiltrations "article.tex" using GapValuationFiltrations.Proofs
