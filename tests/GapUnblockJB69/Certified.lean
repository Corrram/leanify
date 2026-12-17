import GapUnblockJB69.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB69.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB69 "article.tex" using GapUnblockJB69.Proofs
