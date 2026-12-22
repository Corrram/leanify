import GapUnblockJB1429.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1429.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1429 "article.tex" using GapUnblockJB1429.Proofs
