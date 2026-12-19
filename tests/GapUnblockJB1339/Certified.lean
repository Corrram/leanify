import GapUnblockJB1339.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1339.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1339 "article.tex" using GapUnblockJB1339.Proofs
