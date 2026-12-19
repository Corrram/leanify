import GapUnblockJB834.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB834.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB834 "article.tex" using GapUnblockJB834.Proofs
