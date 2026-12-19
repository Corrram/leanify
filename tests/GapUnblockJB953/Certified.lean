import GapUnblockJB953.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB953.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB953 "article.tex" using GapUnblockJB953.Proofs
