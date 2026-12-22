import GapUnblockJB1463.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1463.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1463 "article.tex" using GapUnblockJB1463.Proofs
