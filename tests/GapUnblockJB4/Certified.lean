import GapUnblockJB4.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB4.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB4 "article.tex" using GapUnblockJB4.Proofs
