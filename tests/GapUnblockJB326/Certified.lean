import GapUnblockJB326.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB326.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB326 "article.tex" using GapUnblockJB326.Proofs
