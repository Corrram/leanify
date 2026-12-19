import GapLimitClosureTransport.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLimitClosureTransport.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLimitClosureTransport "article.tex" using GapLimitClosureTransport.Proofs
