import GapUnblockJB792.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB792.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB792 "article.tex" using GapUnblockJB792.Proofs
