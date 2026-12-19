import GapUnblockJB734.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB734.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB734 "article.tex" using GapUnblockJB734.Proofs
