import GapComonadAdjunctionComparisons.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapComonadAdjunctionComparisons.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapComonadAdjunctionComparisons "article.tex" using GapComonadAdjunctionComparisons.Proofs
