import GapUnblockJB625.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB625.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB625 "article.tex" using GapUnblockJB625.Proofs
