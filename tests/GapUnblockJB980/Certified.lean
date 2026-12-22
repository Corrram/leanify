import GapUnblockJB980.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB980.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB980 "article.tex" using GapUnblockJB980.Proofs
