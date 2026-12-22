import GapUnblockJB331.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB331.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB331 "article.tex" using GapUnblockJB331.Proofs
