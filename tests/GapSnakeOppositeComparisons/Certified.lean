import GapSnakeOppositeComparisons.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSnakeOppositeComparisons.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSnakeOppositeComparisons "article.tex" using GapSnakeOppositeComparisons.Proofs
