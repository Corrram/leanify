import GapUnblockJB123.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB123.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB123 "article.tex" using GapUnblockJB123.Proofs
