import GapUnblockJB799.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB799.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB799 "article.tex" using GapUnblockJB799.Proofs
