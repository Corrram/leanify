import GapUnblockJB526.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB526.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB526 "article.tex" using GapUnblockJB526.Proofs
