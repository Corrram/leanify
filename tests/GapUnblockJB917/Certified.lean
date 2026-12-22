import GapUnblockJB917.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB917.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB917 "article.tex" using GapUnblockJB917.Proofs
