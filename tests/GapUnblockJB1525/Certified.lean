import GapUnblockJB1525.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1525.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1525 "article.tex" using GapUnblockJB1525.Proofs
