import GapUnblockJB1032.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1032.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1032 "article.tex" using GapUnblockJB1032.Proofs
