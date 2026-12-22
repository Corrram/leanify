import GapCoverMulticospanComparisonComponents.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoverMulticospanComparisonComponents.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoverMulticospanComparisonComponents "article.tex" using GapCoverMulticospanComparisonComponents.Proofs
