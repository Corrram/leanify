import GapUnblockJB114.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB114.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB114 "article.tex" using GapUnblockJB114.Proofs
