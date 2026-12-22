import GapUnblockJB2039.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB2039.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB2039 "article.tex" using GapUnblockJB2039.Proofs
