import GapUnblockJB407.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB407.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB407 "article.tex" using GapUnblockJB407.Proofs
