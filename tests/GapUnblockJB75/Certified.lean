import GapUnblockJB75.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB75.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB75 "article.tex" using GapUnblockJB75.Proofs
