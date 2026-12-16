import GapUnblockJB22.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB22.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB22 "article.tex" using GapUnblockJB22.Proofs
