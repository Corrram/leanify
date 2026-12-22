import GapUnblockJB986.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB986.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB986 "article.tex" using GapUnblockJB986.Proofs
