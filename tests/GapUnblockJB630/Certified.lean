import GapUnblockJB630.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB630.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB630 "article.tex" using GapUnblockJB630.Proofs
