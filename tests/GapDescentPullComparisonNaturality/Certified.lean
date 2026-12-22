import GapDescentPullComparisonNaturality.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDescentPullComparisonNaturality.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDescentPullComparisonNaturality "article.tex" using GapDescentPullComparisonNaturality.Proofs
