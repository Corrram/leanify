import GapUnblockJB1755.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1755.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1755 "article.tex" using GapUnblockJB1755.Proofs
