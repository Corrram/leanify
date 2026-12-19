import GapDifferentialGradedComparison.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDifferentialGradedComparison.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDifferentialGradedComparison "article.tex" using GapDifferentialGradedComparison.Proofs
