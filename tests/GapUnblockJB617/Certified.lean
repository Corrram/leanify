import GapUnblockJB617.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB617.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB617 "article.tex" using GapUnblockJB617.Proofs
