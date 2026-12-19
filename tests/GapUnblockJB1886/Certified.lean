import GapUnblockJB1886.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1886.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1886 "article.tex" using GapUnblockJB1886.Proofs
