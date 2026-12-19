import GapUnblockJB1923.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1923.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1923 "article.tex" using GapUnblockJB1923.Proofs
