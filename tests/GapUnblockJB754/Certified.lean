import GapUnblockJB754.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB754.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB754 "article.tex" using GapUnblockJB754.Proofs
