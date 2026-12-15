import GapUnblockJB9.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB9.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB9 "article.tex" using GapUnblockJB9.Proofs
