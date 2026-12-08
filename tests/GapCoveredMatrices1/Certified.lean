import GapCoveredMatrices1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoveredMatrices1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoveredMatrices1 "article.tex" using GapCoveredMatrices1.Proofs
