import GapUnblockJB499.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB499.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB499 "article.tex" using GapUnblockJB499.Proofs
