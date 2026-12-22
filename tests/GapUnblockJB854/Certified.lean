import GapUnblockJB854.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB854.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB854 "article.tex" using GapUnblockJB854.Proofs
