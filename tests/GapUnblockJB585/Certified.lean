import GapUnblockJB585.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB585.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB585 "article.tex" using GapUnblockJB585.Proofs
