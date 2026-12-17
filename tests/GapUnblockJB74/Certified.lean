import GapUnblockJB74.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB74.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB74 "article.tex" using GapUnblockJB74.Proofs
