import GapUnblockJB771.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB771.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB771 "article.tex" using GapUnblockJB771.Proofs
