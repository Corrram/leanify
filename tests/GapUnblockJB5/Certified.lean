import GapUnblockJB5.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB5.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB5 "article.tex" using GapUnblockJB5.Proofs
