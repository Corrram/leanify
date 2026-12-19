import GapBaseChangedCharts.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBaseChangedCharts.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBaseChangedCharts "article.tex" using GapBaseChangedCharts.Proofs
