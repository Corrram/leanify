import GapSheafificationPreservingComparisonValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSheafificationPreservingComparisonValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSheafificationPreservingComparisonValues "article.tex" using GapSheafificationPreservingComparisonValues.Proofs
