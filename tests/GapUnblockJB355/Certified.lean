import GapUnblockJB355.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB355.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB355 "article.tex" using GapUnblockJB355.Proofs
