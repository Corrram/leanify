import GapUnblockJB26.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB26.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB26 "article.tex" using GapUnblockJB26.Proofs
