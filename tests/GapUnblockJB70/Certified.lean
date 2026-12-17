import GapUnblockJB70.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB70.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB70 "article.tex" using GapUnblockJB70.Proofs
