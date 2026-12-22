import GapUnblockJB308.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB308.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB308 "article.tex" using GapUnblockJB308.Proofs
