import GapConstantCoproductComparisons.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapConstantCoproductComparisons.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapConstantCoproductComparisons "article.tex" using GapConstantCoproductComparisons.Proofs
