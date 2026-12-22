import GapFiberPropertyTransport.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFiberPropertyTransport.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFiberPropertyTransport "article.tex" using GapFiberPropertyTransport.Proofs
