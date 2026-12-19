import GapUnblockJB439.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB439.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB439 "article.tex" using GapUnblockJB439.Proofs
