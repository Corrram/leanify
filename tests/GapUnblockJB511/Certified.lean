import GapUnblockJB511.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB511.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB511 "article.tex" using GapUnblockJB511.Proofs
