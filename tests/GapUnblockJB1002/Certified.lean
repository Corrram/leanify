import GapUnblockJB1002.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1002.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1002 "article.tex" using GapUnblockJB1002.Proofs
