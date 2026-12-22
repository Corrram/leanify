import GapUnblockJB2095.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB2095.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB2095 "article.tex" using GapUnblockJB2095.Proofs
