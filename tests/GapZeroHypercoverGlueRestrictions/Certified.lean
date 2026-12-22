import GapZeroHypercoverGlueRestrictions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapZeroHypercoverGlueRestrictions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapZeroHypercoverGlueRestrictions "article.tex" using GapZeroHypercoverGlueRestrictions.Proofs
