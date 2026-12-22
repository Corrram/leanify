import GapUnblockJB85.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB85.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB85 "article.tex" using GapUnblockJB85.Proofs
