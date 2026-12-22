import GapUnblockJB623.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB623.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB623 "article.tex" using GapUnblockJB623.Proofs
