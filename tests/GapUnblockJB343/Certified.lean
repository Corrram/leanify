import GapUnblockJB343.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB343.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB343 "article.tex" using GapUnblockJB343.Proofs
