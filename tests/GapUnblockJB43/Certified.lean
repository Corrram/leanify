import GapUnblockJB43.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB43.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB43 "article.tex" using GapUnblockJB43.Proofs
