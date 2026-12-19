import GapUnblockJB521.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB521.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB521 "article.tex" using GapUnblockJB521.Proofs
