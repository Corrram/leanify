import GapUnblockJB973.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB973.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB973 "article.tex" using GapUnblockJB973.Proofs
