import GapUnblockJB755.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB755.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB755 "article.tex" using GapUnblockJB755.Proofs
