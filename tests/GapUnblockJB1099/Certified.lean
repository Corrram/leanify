import GapUnblockJB1099.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1099.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1099 "article.tex" using GapUnblockJB1099.Proofs
