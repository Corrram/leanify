import GapUnblockJB365.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB365.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB365 "article.tex" using GapUnblockJB365.Proofs
