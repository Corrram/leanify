import GapUnblockJB359.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB359.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB359 "article.tex" using GapUnblockJB359.Proofs
