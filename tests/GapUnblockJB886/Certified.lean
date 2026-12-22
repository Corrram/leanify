import GapUnblockJB886.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB886.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB886 "article.tex" using GapUnblockJB886.Proofs
