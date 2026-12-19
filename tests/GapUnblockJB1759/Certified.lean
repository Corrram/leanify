import GapUnblockJB1759.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1759.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1759 "article.tex" using GapUnblockJB1759.Proofs
