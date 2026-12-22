import GapUnblockJB1281.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1281.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1281 "article.tex" using GapUnblockJB1281.Proofs
