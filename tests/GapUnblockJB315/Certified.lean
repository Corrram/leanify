import GapUnblockJB315.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB315.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB315 "article.tex" using GapUnblockJB315.Proofs
