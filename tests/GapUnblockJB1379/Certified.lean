import GapUnblockJB1379.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1379.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1379 "article.tex" using GapUnblockJB1379.Proofs
