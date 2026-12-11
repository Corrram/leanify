import GapCoveredGraphs1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoveredGraphs1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoveredGraphs1 "article.tex" using GapCoveredGraphs1.Proofs
