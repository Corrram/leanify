import GapUnblockJB907.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB907.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB907 "article.tex" using GapUnblockJB907.Proofs
