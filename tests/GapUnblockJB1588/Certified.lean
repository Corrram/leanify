import GapUnblockJB1588.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1588.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1588 "article.tex" using GapUnblockJB1588.Proofs
