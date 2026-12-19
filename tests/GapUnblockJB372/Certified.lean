import GapUnblockJB372.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB372.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB372 "article.tex" using GapUnblockJB372.Proofs
