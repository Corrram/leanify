import GapUnblockJB1902.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1902.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1902 "article.tex" using GapUnblockJB1902.Proofs
