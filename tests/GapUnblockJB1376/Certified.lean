import GapUnblockJB1376.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1376.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1376 "article.tex" using GapUnblockJB1376.Proofs
