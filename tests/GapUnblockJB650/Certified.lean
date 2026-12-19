import GapUnblockJB650.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB650.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB650 "article.tex" using GapUnblockJB650.Proofs
