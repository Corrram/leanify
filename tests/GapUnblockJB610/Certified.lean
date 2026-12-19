import GapUnblockJB610.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB610.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB610 "article.tex" using GapUnblockJB610.Proofs
