import GapUnblockJB862.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB862.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB862 "article.tex" using GapUnblockJB862.Proofs
