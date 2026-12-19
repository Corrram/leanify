import GapUnblockJB1657.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1657.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1657 "article.tex" using GapUnblockJB1657.Proofs
