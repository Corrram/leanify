import GapUnblockJB1096.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1096.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1096 "article.tex" using GapUnblockJB1096.Proofs
