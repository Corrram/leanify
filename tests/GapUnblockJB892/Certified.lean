import GapUnblockJB892.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB892.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB892 "article.tex" using GapUnblockJB892.Proofs
