import GapNumbersAnalysis2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapNumbersAnalysis2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapNumbersAnalysis2 "article.tex" using GapNumbersAnalysis2.Proofs
