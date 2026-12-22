import GapUnblockJB474.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB474.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB474 "article.tex" using GapUnblockJB474.Proofs
