import GapUnblockJB318.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB318.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB318 "article.tex" using GapUnblockJB318.Proofs
