import GapUnblockJB99.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB99.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB99 "article.tex" using GapUnblockJB99.Proofs
