import GapUnblockJB967.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB967.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB967 "article.tex" using GapUnblockJB967.Proofs
