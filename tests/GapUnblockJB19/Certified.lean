import GapUnblockJB19.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB19.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB19 "article.tex" using GapUnblockJB19.Proofs
