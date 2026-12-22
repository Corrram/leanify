import GapLocalIsomorphismTransport.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLocalIsomorphismTransport.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLocalIsomorphismTransport "article.tex" using GapLocalIsomorphismTransport.Proofs
