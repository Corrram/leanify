import GapUnblockJB904.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB904.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB904 "article.tex" using GapUnblockJB904.Proofs
