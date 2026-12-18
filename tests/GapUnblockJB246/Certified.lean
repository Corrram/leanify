import GapUnblockJB246.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB246.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB246 "article.tex" using GapUnblockJB246.Proofs
