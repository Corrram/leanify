import GapUnblockJB763.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB763.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB763 "article.tex" using GapUnblockJB763.Proofs
