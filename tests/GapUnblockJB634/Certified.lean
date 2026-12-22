import GapUnblockJB634.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB634.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB634 "article.tex" using GapUnblockJB634.Proofs
