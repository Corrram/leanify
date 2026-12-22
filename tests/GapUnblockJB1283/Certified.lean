import GapUnblockJB1283.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1283.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1283 "article.tex" using GapUnblockJB1283.Proofs
