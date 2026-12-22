import GapUnblockJB167.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB167.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB167 "article.tex" using GapUnblockJB167.Proofs
