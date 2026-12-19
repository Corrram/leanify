import GapUnblockJB760.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB760.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB760 "article.tex" using GapUnblockJB760.Proofs
