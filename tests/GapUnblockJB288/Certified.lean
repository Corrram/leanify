import GapUnblockJB288.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB288.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB288 "article.tex" using GapUnblockJB288.Proofs
