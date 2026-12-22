import GapUnblockJB1453.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1453.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1453 "article.tex" using GapUnblockJB1453.Proofs
