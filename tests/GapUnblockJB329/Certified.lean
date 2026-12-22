import GapUnblockJB329.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB329.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB329 "article.tex" using GapUnblockJB329.Proofs
