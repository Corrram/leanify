import GapUnblockJB485.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB485.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB485 "article.tex" using GapUnblockJB485.Proofs
