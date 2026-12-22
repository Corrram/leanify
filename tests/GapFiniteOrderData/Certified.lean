import GapFiniteOrderData.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFiniteOrderData.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFiniteOrderData "article.tex" using GapFiniteOrderData.Proofs
