import GapUnblockJB893.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB893.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB893 "article.tex" using GapUnblockJB893.Proofs
