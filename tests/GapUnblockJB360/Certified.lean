import GapUnblockJB360.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB360.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB360 "article.tex" using GapUnblockJB360.Proofs
