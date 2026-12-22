import GapUnblockJB636.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB636.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB636 "article.tex" using GapUnblockJB636.Proofs
