import GapUnblockJB1374.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1374.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1374 "article.tex" using GapUnblockJB1374.Proofs
