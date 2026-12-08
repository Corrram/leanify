import GapNumbersAnalysis3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapNumbersAnalysis3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapNumbersAnalysis3 "article.tex" using GapNumbersAnalysis3.Proofs
