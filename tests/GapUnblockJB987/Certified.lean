import GapUnblockJB987.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB987.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB987 "article.tex" using GapUnblockJB987.Proofs
