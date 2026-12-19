import GapUnblockJB992.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB992.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB992 "article.tex" using GapUnblockJB992.Proofs
