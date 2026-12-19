import GapUnblockJB465.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB465.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB465 "article.tex" using GapUnblockJB465.Proofs
