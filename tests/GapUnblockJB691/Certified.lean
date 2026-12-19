import GapUnblockJB691.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB691.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB691 "article.tex" using GapUnblockJB691.Proofs
