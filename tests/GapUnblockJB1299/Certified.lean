import GapUnblockJB1299.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1299.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1299 "article.tex" using GapUnblockJB1299.Proofs
