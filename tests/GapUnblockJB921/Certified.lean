import GapUnblockJB921.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB921.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB921 "article.tex" using GapUnblockJB921.Proofs
