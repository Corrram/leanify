import GapUnblockJB2034.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB2034.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB2034 "article.tex" using GapUnblockJB2034.Proofs
