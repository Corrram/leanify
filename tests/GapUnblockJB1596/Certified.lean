import GapUnblockJB1596.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1596.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1596 "article.tex" using GapUnblockJB1596.Proofs
