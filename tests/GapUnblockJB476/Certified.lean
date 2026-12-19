import GapUnblockJB476.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB476.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB476 "article.tex" using GapUnblockJB476.Proofs
