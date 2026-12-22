import GapUnblockJB1027.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1027.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1027 "article.tex" using GapUnblockJB1027.Proofs
