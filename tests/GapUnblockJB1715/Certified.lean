import GapUnblockJB1715.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1715.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1715 "article.tex" using GapUnblockJB1715.Proofs
