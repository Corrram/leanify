import GapUnblockJB50.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB50.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB50 "article.tex" using GapUnblockJB50.Proofs
