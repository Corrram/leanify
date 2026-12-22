import GapBiconeIndexTransport.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBiconeIndexTransport.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBiconeIndexTransport "article.tex" using GapBiconeIndexTransport.Proofs
