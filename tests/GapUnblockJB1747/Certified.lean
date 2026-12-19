import GapUnblockJB1747.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1747.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1747 "article.tex" using GapUnblockJB1747.Proofs
