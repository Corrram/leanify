import GapUnblockJB502.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB502.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB502 "article.tex" using GapUnblockJB502.Proofs
