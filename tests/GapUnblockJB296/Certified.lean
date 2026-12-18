import GapUnblockJB296.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB296.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB296 "article.tex" using GapUnblockJB296.Proofs
