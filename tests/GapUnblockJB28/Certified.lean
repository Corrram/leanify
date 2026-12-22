import GapUnblockJB28.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB28.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB28 "article.tex" using GapUnblockJB28.Proofs
