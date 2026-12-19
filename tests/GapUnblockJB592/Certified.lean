import GapUnblockJB592.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB592.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB592 "article.tex" using GapUnblockJB592.Proofs
