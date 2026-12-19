import GapUnblockJB747.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB747.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB747 "article.tex" using GapUnblockJB747.Proofs
