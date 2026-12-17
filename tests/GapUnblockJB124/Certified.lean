import GapUnblockJB124.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB124.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB124 "article.tex" using GapUnblockJB124.Proofs
