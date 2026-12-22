import GapUnblockJB409.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB409.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB409 "article.tex" using GapUnblockJB409.Proofs
