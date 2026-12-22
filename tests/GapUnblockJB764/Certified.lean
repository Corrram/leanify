import GapUnblockJB764.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB764.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB764 "article.tex" using GapUnblockJB764.Proofs
