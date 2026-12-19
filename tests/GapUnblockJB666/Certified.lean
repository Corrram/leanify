import GapUnblockJB666.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB666.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB666 "article.tex" using GapUnblockJB666.Proofs
