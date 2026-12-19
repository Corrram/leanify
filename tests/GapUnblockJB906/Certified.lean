import GapUnblockJB906.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB906.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB906 "article.tex" using GapUnblockJB906.Proofs
