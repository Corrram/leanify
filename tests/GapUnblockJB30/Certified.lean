import GapUnblockJB30.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB30.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB30 "article.tex" using GapUnblockJB30.Proofs
