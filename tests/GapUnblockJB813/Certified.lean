import GapUnblockJB813.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB813.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB813 "article.tex" using GapUnblockJB813.Proofs
