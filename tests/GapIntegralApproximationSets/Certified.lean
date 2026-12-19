import GapIntegralApproximationSets.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapIntegralApproximationSets.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapIntegralApproximationSets "article.tex" using GapIntegralApproximationSets.Proofs
