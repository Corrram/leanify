import GapUnblockJB694.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB694.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB694 "article.tex" using GapUnblockJB694.Proofs
