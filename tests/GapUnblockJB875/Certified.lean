import GapUnblockJB875.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB875.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB875 "article.tex" using GapUnblockJB875.Proofs
