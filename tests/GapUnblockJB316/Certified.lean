import GapUnblockJB316.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB316.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB316 "article.tex" using GapUnblockJB316.Proofs
