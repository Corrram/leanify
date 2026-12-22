import GapUnblockJB624.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB624.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB624 "article.tex" using GapUnblockJB624.Proofs
