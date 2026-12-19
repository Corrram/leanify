import GapPushoutArrowTransport.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPushoutArrowTransport.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPushoutArrowTransport "article.tex" using GapPushoutArrowTransport.Proofs
