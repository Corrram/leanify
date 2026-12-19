import GapUnblockJB895.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB895.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB895 "article.tex" using GapUnblockJB895.Proofs
