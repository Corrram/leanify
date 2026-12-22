import GapUnblockJB801.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB801.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB801 "article.tex" using GapUnblockJB801.Proofs
