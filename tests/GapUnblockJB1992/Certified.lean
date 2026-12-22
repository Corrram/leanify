import GapUnblockJB1992.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1992.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1992 "article.tex" using GapUnblockJB1992.Proofs
