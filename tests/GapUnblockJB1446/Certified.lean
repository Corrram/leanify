import GapUnblockJB1446.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1446.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1446 "article.tex" using GapUnblockJB1446.Proofs
