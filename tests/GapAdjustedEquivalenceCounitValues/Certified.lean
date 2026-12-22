import GapAdjustedEquivalenceCounitValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAdjustedEquivalenceCounitValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAdjustedEquivalenceCounitValues "article.tex" using GapAdjustedEquivalenceCounitValues.Proofs
