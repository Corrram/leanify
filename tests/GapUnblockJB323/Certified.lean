import GapUnblockJB323.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB323.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB323 "article.tex" using GapUnblockJB323.Proofs
