import GapUnblockJB353.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB353.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB353 "article.tex" using GapUnblockJB353.Proofs
