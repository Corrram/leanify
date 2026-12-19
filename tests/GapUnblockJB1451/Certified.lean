import GapUnblockJB1451.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1451.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1451 "article.tex" using GapUnblockJB1451.Proofs
