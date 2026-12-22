import GapUnblockJB679.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB679.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB679 "article.tex" using GapUnblockJB679.Proofs
