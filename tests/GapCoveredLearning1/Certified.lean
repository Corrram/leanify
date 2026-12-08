import GapCoveredLearning1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoveredLearning1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoveredLearning1 "article.tex" using GapCoveredLearning1.Proofs
