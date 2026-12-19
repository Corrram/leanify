import GapUnblockJB584.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB584.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB584 "article.tex" using GapUnblockJB584.Proofs
