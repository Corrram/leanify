import GapUnblockJB1389.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1389.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1389 "article.tex" using GapUnblockJB1389.Proofs
