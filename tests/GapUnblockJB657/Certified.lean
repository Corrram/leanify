import GapUnblockJB657.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB657.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB657 "article.tex" using GapUnblockJB657.Proofs
