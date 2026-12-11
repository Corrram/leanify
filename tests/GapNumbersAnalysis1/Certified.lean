import GapNumbersAnalysis1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapNumbersAnalysis1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapNumbersAnalysis1 "article.tex" using GapNumbersAnalysis1.Proofs
