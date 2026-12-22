import GapUnblockJB152.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB152.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB152 "article.tex" using GapUnblockJB152.Proofs
