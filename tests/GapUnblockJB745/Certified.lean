import GapUnblockJB745.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB745.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB745 "article.tex" using GapUnblockJB745.Proofs
