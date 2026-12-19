import GapUnblockJB778.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB778.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB778 "article.tex" using GapUnblockJB778.Proofs
