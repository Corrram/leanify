import GapUnblockJB201.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB201.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB201 "article.tex" using GapUnblockJB201.Proofs
