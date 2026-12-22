import GapUnblockJB254.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB254.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB254 "article.tex" using GapUnblockJB254.Proofs
