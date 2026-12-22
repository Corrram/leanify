import GapUnblockJB385.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB385.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB385 "article.tex" using GapUnblockJB385.Proofs
