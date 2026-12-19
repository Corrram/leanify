import GapUnblockJB1772.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1772.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1772 "article.tex" using GapUnblockJB1772.Proofs
