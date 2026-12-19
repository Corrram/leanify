import GapUnblockJB1895.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1895.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1895 "article.tex" using GapUnblockJB1895.Proofs
