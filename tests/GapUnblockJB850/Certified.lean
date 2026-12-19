import GapUnblockJB850.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB850.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB850 "article.tex" using GapUnblockJB850.Proofs
