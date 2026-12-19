import GapUnblockJB647.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB647.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB647 "article.tex" using GapUnblockJB647.Proofs
