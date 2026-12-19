import GapLieImageTransport.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLieImageTransport.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLieImageTransport "article.tex" using GapLieImageTransport.Proofs
