import GapUnblockJB823.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB823.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB823 "article.tex" using GapUnblockJB823.Proofs
