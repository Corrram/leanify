import GapComonadComparisonAdjointObjects.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapComonadComparisonAdjointObjects.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapComonadComparisonAdjointObjects "article.tex" using GapComonadComparisonAdjointObjects.Proofs
