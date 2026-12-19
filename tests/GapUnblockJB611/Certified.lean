import GapUnblockJB611.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB611.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB611 "article.tex" using GapUnblockJB611.Proofs
