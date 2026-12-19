import GapUnblockJB751.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB751.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB751 "article.tex" using GapUnblockJB751.Proofs
