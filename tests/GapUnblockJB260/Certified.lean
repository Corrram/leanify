import GapUnblockJB260.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB260.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB260 "article.tex" using GapUnblockJB260.Proofs
