import GapUnblockJB34.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB34.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB34 "article.tex" using GapUnblockJB34.Proofs
