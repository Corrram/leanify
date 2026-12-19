import GapUnblockJB431.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB431.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB431 "article.tex" using GapUnblockJB431.Proofs
