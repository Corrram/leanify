import GapUnblockJB1762.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1762.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1762 "article.tex" using GapUnblockJB1762.Proofs
