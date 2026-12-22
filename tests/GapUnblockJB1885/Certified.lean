import GapUnblockJB1885.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1885.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1885 "article.tex" using GapUnblockJB1885.Proofs
