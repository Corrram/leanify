import GapUnblockJB860.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB860.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB860 "article.tex" using GapUnblockJB860.Proofs
