import GapUnblockJB995.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB995.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB995 "article.tex" using GapUnblockJB995.Proofs
