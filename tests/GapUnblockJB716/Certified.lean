import GapUnblockJB716.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB716.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB716 "article.tex" using GapUnblockJB716.Proofs
