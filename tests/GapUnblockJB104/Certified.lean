import GapUnblockJB104.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB104.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB104 "article.tex" using GapUnblockJB104.Proofs
