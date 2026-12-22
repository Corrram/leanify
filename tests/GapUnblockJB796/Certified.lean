import GapUnblockJB796.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB796.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB796 "article.tex" using GapUnblockJB796.Proofs
