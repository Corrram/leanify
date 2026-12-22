import GapUnblockJB1769.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1769.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1769 "article.tex" using GapUnblockJB1769.Proofs
