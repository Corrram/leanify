import GapUnblockJB29.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB29.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB29 "article.tex" using GapUnblockJB29.Proofs
