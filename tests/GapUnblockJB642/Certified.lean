import GapUnblockJB642.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB642.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB642 "article.tex" using GapUnblockJB642.Proofs
