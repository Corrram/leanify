import GapUnblockJB1565.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1565.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1565 "article.tex" using GapUnblockJB1565.Proofs
