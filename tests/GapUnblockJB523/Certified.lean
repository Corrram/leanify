import GapUnblockJB523.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB523.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB523 "article.tex" using GapUnblockJB523.Proofs
