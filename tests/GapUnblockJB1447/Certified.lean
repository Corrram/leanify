import GapUnblockJB1447.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1447.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1447 "article.tex" using GapUnblockJB1447.Proofs
