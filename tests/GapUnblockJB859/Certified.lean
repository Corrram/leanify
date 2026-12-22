import GapUnblockJB859.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB859.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB859 "article.tex" using GapUnblockJB859.Proofs
