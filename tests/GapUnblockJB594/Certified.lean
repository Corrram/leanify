import GapUnblockJB594.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB594.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB594 "article.tex" using GapUnblockJB594.Proofs
