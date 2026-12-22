import GapUnblockJB535.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB535.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB535 "article.tex" using GapUnblockJB535.Proofs
