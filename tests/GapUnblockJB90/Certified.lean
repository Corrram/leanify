import GapUnblockJB90.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB90.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB90 "article.tex" using GapUnblockJB90.Proofs
