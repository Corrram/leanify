import GapSchemeChartOpenArrow.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSchemeChartOpenArrow.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSchemeChartOpenArrow "article.tex" using GapSchemeChartOpenArrow.Proofs
