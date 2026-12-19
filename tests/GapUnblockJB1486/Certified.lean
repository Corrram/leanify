import GapUnblockJB1486.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1486.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1486 "article.tex" using GapUnblockJB1486.Proofs
