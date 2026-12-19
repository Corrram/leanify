import GapUnblockJB682.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB682.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB682 "article.tex" using GapUnblockJB682.Proofs
