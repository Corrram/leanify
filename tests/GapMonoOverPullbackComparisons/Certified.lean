import GapMonoOverPullbackComparisons.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMonoOverPullbackComparisons.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMonoOverPullbackComparisons "article.tex" using GapMonoOverPullbackComparisons.Proofs
