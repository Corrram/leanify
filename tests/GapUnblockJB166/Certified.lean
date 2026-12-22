import GapUnblockJB166.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB166.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB166 "article.tex" using GapUnblockJB166.Proofs
