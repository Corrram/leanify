import GapUnblockJB312.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB312.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB312 "article.tex" using GapUnblockJB312.Proofs
