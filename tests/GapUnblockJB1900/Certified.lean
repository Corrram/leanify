import GapUnblockJB1900.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1900.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1900 "article.tex" using GapUnblockJB1900.Proofs
