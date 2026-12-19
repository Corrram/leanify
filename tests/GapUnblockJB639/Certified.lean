import GapUnblockJB639.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB639.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB639 "article.tex" using GapUnblockJB639.Proofs
