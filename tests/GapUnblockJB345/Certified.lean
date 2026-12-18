import GapUnblockJB345.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB345.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB345 "article.tex" using GapUnblockJB345.Proofs
