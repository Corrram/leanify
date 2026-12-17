import GapUnblockJB92.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB92.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB92 "article.tex" using GapUnblockJB92.Proofs
