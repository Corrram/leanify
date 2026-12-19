import GapUnblockJB1722.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1722.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1722 "article.tex" using GapUnblockJB1722.Proofs
