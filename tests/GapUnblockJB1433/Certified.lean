import GapUnblockJB1433.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1433.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1433 "article.tex" using GapUnblockJB1433.Proofs
