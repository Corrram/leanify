import GapUnblockJB1277.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1277.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1277 "article.tex" using GapUnblockJB1277.Proofs
