import GapUnblockJB87.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB87.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB87 "article.tex" using GapUnblockJB87.Proofs
