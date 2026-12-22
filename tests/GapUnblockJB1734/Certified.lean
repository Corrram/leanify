import GapUnblockJB1734.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1734.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1734 "article.tex" using GapUnblockJB1734.Proofs
