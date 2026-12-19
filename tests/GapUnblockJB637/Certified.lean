import GapUnblockJB637.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB637.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB637 "article.tex" using GapUnblockJB637.Proofs
