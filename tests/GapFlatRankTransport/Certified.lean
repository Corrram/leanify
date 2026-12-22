import GapFlatRankTransport.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFlatRankTransport.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFlatRankTransport "article.tex" using GapFlatRankTransport.Proofs
