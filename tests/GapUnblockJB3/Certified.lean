import GapUnblockJB3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB3 "article.tex" using GapUnblockJB3.Proofs
