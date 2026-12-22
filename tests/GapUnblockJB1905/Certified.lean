import GapUnblockJB1905.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1905.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1905 "article.tex" using GapUnblockJB1905.Proofs
