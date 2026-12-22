import GapUnblockJB954.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB954.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB954 "article.tex" using GapUnblockJB954.Proofs
