import GapUnblockJB638.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB638.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB638 "article.tex" using GapUnblockJB638.Proofs
