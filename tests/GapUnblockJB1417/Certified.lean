import GapUnblockJB1417.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1417.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1417 "article.tex" using GapUnblockJB1417.Proofs
