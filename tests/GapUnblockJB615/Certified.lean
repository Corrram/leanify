import GapUnblockJB615.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB615.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB615 "article.tex" using GapUnblockJB615.Proofs
