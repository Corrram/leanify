import GapUnblockJB125.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB125.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB125 "article.tex" using GapUnblockJB125.Proofs
