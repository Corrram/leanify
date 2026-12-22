import GapUnblockJB1689.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1689.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1689 "article.tex" using GapUnblockJB1689.Proofs
