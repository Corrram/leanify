import GapUnblockJB1605.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1605.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1605 "article.tex" using GapUnblockJB1605.Proofs
