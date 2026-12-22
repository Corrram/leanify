import GapUnblockJB1840.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1840.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1840 "article.tex" using GapUnblockJB1840.Proofs
