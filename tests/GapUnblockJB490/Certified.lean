import GapUnblockJB490.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB490.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB490 "article.tex" using GapUnblockJB490.Proofs
