import GapUnblockJB39.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB39.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB39 "article.tex" using GapUnblockJB39.Proofs
