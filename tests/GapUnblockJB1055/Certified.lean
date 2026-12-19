import GapUnblockJB1055.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1055.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1055 "article.tex" using GapUnblockJB1055.Proofs
