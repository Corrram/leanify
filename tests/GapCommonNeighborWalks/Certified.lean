import GapCommonNeighborWalks.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCommonNeighborWalks.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCommonNeighborWalks "article.tex" using GapCommonNeighborWalks.Proofs
