import GapLeftFractionNegativeValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLeftFractionNegativeValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLeftFractionNegativeValues "article.tex" using GapLeftFractionNegativeValues.Proofs
