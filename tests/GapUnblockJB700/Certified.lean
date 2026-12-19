import GapUnblockJB700.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB700.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB700 "article.tex" using GapUnblockJB700.Proofs
