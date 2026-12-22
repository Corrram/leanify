import GapUnblockJB364.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB364.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB364 "article.tex" using GapUnblockJB364.Proofs
