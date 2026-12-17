import GapUnblockJB119.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB119.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB119 "article.tex" using GapUnblockJB119.Proofs
