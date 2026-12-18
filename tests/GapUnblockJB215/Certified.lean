import GapUnblockJB215.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB215.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB215 "article.tex" using GapUnblockJB215.Proofs
