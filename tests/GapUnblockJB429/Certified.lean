import GapUnblockJB429.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB429.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB429 "article.tex" using GapUnblockJB429.Proofs
