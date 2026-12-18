import GapUnblockJB272.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB272.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB272 "article.tex" using GapUnblockJB272.Proofs
