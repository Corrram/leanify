import GapUnblockJB1814.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1814.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1814 "article.tex" using GapUnblockJB1814.Proofs
