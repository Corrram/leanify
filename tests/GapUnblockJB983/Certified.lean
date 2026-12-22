import GapUnblockJB983.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB983.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB983 "article.tex" using GapUnblockJB983.Proofs
