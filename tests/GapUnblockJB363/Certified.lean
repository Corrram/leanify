import GapUnblockJB363.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB363.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB363 "article.tex" using GapUnblockJB363.Proofs
