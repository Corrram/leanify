import GapUnblockJB136.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB136.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB136 "article.tex" using GapUnblockJB136.Proofs
