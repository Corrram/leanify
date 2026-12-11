import GapCoveredAnalyticnumbertheory1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoveredAnalyticnumbertheory1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoveredAnalyticnumbertheory1 "article.tex" using GapCoveredAnalyticnumbertheory1.Proofs
