import GapUnblockJB438.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB438.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB438 "article.tex" using GapUnblockJB438.Proofs
