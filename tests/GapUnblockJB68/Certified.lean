import GapUnblockJB68.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB68.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB68 "article.tex" using GapUnblockJB68.Proofs
