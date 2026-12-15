import GapUnblockJB7.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB7.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB7 "article.tex" using GapUnblockJB7.Proofs
