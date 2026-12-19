import GapUnblockJB1877.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1877.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1877 "article.tex" using GapUnblockJB1877.Proofs
