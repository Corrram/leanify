import GapUnblockJB423.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB423.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB423 "article.tex" using GapUnblockJB423.Proofs
