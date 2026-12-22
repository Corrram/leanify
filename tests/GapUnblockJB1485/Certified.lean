import GapUnblockJB1485.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1485.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1485 "article.tex" using GapUnblockJB1485.Proofs
