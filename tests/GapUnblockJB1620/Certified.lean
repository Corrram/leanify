import GapUnblockJB1620.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1620.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1620 "article.tex" using GapUnblockJB1620.Proofs
