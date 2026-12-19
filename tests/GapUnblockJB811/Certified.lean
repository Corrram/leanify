import GapUnblockJB811.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB811.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB811 "article.tex" using GapUnblockJB811.Proofs
