import GapUnblockJB869.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB869.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB869 "article.tex" using GapUnblockJB869.Proofs
