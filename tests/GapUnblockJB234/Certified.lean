import GapUnblockJB234.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB234.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB234 "article.tex" using GapUnblockJB234.Proofs
