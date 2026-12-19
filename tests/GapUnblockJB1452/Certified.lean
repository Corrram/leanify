import GapUnblockJB1452.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1452.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1452 "article.tex" using GapUnblockJB1452.Proofs
