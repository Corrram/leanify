import GapUnblockJB769.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB769.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB769 "article.tex" using GapUnblockJB769.Proofs
