import GapUnblockJB313.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB313.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB313 "article.tex" using GapUnblockJB313.Proofs
