import GapUnblockJB351.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB351.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB351 "article.tex" using GapUnblockJB351.Proofs
