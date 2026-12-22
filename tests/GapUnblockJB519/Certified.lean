import GapUnblockJB519.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB519.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB519 "article.tex" using GapUnblockJB519.Proofs
