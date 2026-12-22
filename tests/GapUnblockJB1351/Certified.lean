import GapUnblockJB1351.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1351.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1351 "article.tex" using GapUnblockJB1351.Proofs
