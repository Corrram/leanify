import GapCostructuredSliceComparisonValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCostructuredSliceComparisonValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCostructuredSliceComparisonValues "article.tex" using GapCostructuredSliceComparisonValues.Proofs
