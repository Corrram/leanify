import GapUnblockJB731.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB731.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB731 "article.tex" using GapUnblockJB731.Proofs
