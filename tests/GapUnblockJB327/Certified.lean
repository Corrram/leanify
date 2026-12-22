import GapUnblockJB327.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB327.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB327 "article.tex" using GapUnblockJB327.Proofs
