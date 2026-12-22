import GapUnblockJB344.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB344.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB344 "article.tex" using GapUnblockJB344.Proofs
