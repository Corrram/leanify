import GapUnblockJB410.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB410.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB410 "article.tex" using GapUnblockJB410.Proofs
