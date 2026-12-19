import GapUnblockJB1026.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1026.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1026 "article.tex" using GapUnblockJB1026.Proofs
