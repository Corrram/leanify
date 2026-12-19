import GapUnblockJB855.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB855.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB855 "article.tex" using GapUnblockJB855.Proofs
