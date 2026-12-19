import GapUnblockJB561.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB561.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB561 "article.tex" using GapUnblockJB561.Proofs
