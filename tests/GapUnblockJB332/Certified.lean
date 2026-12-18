import GapUnblockJB332.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB332.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB332 "article.tex" using GapUnblockJB332.Proofs
