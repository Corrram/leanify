import GapUnblockJB109.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB109.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB109 "article.tex" using GapUnblockJB109.Proofs
