import GapUnblockJB1744.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1744.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1744 "article.tex" using GapUnblockJB1744.Proofs
