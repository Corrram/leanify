import GapUnblockJB899.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB899.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB899 "article.tex" using GapUnblockJB899.Proofs
