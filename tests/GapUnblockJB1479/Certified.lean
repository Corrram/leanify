import GapUnblockJB1479.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1479.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1479 "article.tex" using GapUnblockJB1479.Proofs
