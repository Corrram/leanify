import GapUnblockJB1785.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1785.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1785 "article.tex" using GapUnblockJB1785.Proofs
