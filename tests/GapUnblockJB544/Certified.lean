import GapUnblockJB544.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB544.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB544 "article.tex" using GapUnblockJB544.Proofs
