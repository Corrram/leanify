import GapUnblockJB111.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB111.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB111 "article.tex" using GapUnblockJB111.Proofs
