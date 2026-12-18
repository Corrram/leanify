import GapUnblockJB282.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB282.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB282 "article.tex" using GapUnblockJB282.Proofs
