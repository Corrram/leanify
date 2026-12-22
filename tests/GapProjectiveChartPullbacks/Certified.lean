import GapProjectiveChartPullbacks.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapProjectiveChartPullbacks.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapProjectiveChartPullbacks "article.tex" using GapProjectiveChartPullbacks.Proofs
