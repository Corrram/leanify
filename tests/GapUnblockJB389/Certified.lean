import GapUnblockJB389.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB389.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB389 "article.tex" using GapUnblockJB389.Proofs
