import GapUnblockJB1867.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1867.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1867 "article.tex" using GapUnblockJB1867.Proofs
