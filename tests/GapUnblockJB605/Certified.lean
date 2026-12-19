import GapUnblockJB605.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB605.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB605 "article.tex" using GapUnblockJB605.Proofs
