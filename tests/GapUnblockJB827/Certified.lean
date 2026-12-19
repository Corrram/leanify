import GapUnblockJB827.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB827.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB827 "article.tex" using GapUnblockJB827.Proofs
