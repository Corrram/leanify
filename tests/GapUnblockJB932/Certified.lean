import GapUnblockJB932.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB932.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB932 "article.tex" using GapUnblockJB932.Proofs
