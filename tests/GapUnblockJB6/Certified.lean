import GapUnblockJB6.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB6.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB6 "article.tex" using GapUnblockJB6.Proofs
