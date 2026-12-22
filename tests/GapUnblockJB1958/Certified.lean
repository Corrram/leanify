import GapUnblockJB1958.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1958.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1958 "article.tex" using GapUnblockJB1958.Proofs
