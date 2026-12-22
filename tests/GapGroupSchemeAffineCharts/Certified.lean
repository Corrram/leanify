import GapGroupSchemeAffineCharts.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapGroupSchemeAffineCharts.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapGroupSchemeAffineCharts "article.tex" using GapGroupSchemeAffineCharts.Proofs
