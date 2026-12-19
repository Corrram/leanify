import GapUnblockJB699.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB699.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB699 "article.tex" using GapUnblockJB699.Proofs
