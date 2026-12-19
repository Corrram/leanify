import GapUnblockJB514.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB514.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB514 "article.tex" using GapUnblockJB514.Proofs
