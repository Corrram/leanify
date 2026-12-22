import GapUnblockJB1075.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1075.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1075 "article.tex" using GapUnblockJB1075.Proofs
