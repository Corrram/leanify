import GapUnblockJB352.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB352.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB352 "article.tex" using GapUnblockJB352.Proofs
