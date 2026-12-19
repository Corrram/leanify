import GapUnblockJB866.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB866.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB866 "article.tex" using GapUnblockJB866.Proofs
