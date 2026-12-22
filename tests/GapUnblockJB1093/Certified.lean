import GapUnblockJB1093.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1093.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1093 "article.tex" using GapUnblockJB1093.Proofs
