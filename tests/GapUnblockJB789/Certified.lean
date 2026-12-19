import GapUnblockJB789.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB789.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB789 "article.tex" using GapUnblockJB789.Proofs
