import GapUnblockJB1496.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1496.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1496 "article.tex" using GapUnblockJB1496.Proofs
