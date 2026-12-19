import GapUnblockJB2209.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB2209.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB2209 "article.tex" using GapUnblockJB2209.Proofs
