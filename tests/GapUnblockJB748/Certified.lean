import GapUnblockJB748.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB748.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB748 "article.tex" using GapUnblockJB748.Proofs
