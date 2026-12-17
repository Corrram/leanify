import GapUnblockJB142.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB142.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB142 "article.tex" using GapUnblockJB142.Proofs
