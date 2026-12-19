import GapUnblockJB556.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB556.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB556 "article.tex" using GapUnblockJB556.Proofs
