import GapUnblockJB1745.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1745.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1745 "article.tex" using GapUnblockJB1745.Proofs
