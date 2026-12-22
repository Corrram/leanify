import GapUnblockJB339.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB339.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB339 "article.tex" using GapUnblockJB339.Proofs
