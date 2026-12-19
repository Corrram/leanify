import GapCoverRefinementLegs.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoverRefinementLegs.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoverRefinementLegs "article.tex" using GapCoverRefinementLegs.Proofs
