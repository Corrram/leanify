import GapUnblockJB397.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB397.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB397 "article.tex" using GapUnblockJB397.Proofs
