import GapUnblockJB1104.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1104.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1104 "article.tex" using GapUnblockJB1104.Proofs
