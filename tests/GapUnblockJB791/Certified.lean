import GapUnblockJB791.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB791.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB791 "article.tex" using GapUnblockJB791.Proofs
