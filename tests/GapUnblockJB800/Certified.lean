import GapUnblockJB800.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB800.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB800 "article.tex" using GapUnblockJB800.Proofs
