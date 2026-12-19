import GapUnblockJB1623.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1623.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1623 "article.tex" using GapUnblockJB1623.Proofs
