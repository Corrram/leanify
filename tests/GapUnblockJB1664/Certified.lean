import GapUnblockJB1664.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1664.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1664 "article.tex" using GapUnblockJB1664.Proofs
