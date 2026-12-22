import GapUnblockJB743.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB743.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB743 "article.tex" using GapUnblockJB743.Proofs
