import GapUnblockJB856.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB856.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB856 "article.tex" using GapUnblockJB856.Proofs
