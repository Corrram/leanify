import GapUnblockJB1559.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1559.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1559 "article.tex" using GapUnblockJB1559.Proofs
