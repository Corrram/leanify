import GapUnblockJB750.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB750.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB750 "article.tex" using GapUnblockJB750.Proofs
