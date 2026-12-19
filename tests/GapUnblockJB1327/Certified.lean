import GapUnblockJB1327.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1327.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1327 "article.tex" using GapUnblockJB1327.Proofs
