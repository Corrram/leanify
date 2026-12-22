import GapUnblockJB362.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB362.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB362 "article.tex" using GapUnblockJB362.Proofs
