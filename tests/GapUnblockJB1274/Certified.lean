import GapUnblockJB1274.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1274.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1274 "article.tex" using GapUnblockJB1274.Proofs
