import GapUnblockJB350.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB350.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB350 "article.tex" using GapUnblockJB350.Proofs
