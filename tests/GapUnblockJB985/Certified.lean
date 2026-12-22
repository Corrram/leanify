import GapUnblockJB985.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB985.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB985 "article.tex" using GapUnblockJB985.Proofs
