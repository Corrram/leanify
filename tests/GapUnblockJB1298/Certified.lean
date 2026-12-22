import GapUnblockJB1298.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1298.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1298 "article.tex" using GapUnblockJB1298.Proofs
