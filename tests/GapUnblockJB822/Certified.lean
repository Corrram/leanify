import GapUnblockJB822.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB822.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB822 "article.tex" using GapUnblockJB822.Proofs
