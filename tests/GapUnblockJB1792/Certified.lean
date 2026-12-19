import GapUnblockJB1792.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1792.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1792 "article.tex" using GapUnblockJB1792.Proofs
