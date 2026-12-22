import GapPowerSeriesIntegralModels.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPowerSeriesIntegralModels.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPowerSeriesIntegralModels "article.tex" using GapPowerSeriesIntegralModels.Proofs
