import GapUnblockJB1472.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1472.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1472 "article.tex" using GapUnblockJB1472.Proofs
