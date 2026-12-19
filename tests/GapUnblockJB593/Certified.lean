import GapUnblockJB593.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB593.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB593 "article.tex" using GapUnblockJB593.Proofs
