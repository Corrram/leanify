import GapCartesianComonoidComparisonValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCartesianComonoidComparisonValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCartesianComonoidComparisonValues "article.tex" using GapCartesianComonoidComparisonValues.Proofs
