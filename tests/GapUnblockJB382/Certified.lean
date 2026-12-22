import GapUnblockJB382.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB382.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB382 "article.tex" using GapUnblockJB382.Proofs
