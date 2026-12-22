import GapUnblockJB412.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB412.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB412 "article.tex" using GapUnblockJB412.Proofs
