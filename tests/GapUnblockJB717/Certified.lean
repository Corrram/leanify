import GapUnblockJB717.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB717.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB717 "article.tex" using GapUnblockJB717.Proofs
