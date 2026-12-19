import GapUnblockJB722.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB722.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB722 "article.tex" using GapUnblockJB722.Proofs
