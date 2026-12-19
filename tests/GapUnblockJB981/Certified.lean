import GapUnblockJB981.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB981.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB981 "article.tex" using GapUnblockJB981.Proofs
