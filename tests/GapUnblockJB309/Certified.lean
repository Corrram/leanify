import GapUnblockJB309.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB309.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB309 "article.tex" using GapUnblockJB309.Proofs
