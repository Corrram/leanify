import GapUnblockJB1894.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1894.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1894 "article.tex" using GapUnblockJB1894.Proofs
