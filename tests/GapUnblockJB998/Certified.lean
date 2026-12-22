import GapUnblockJB998.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB998.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB998 "article.tex" using GapUnblockJB998.Proofs
