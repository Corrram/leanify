import GapUnblockJB334.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB334.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB334 "article.tex" using GapUnblockJB334.Proofs
