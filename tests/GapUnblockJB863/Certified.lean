import GapUnblockJB863.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB863.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB863 "article.tex" using GapUnblockJB863.Proofs
