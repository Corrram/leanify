import GapUnblockJB143.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB143.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB143 "article.tex" using GapUnblockJB143.Proofs
