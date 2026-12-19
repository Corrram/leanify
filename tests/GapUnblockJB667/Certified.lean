import GapUnblockJB667.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB667.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB667 "article.tex" using GapUnblockJB667.Proofs
