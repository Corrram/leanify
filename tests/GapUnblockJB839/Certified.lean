import GapUnblockJB839.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB839.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB839 "article.tex" using GapUnblockJB839.Proofs
