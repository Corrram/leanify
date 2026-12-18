import GapUnblockJB236.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB236.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB236 "article.tex" using GapUnblockJB236.Proofs
