import GapCommaMapEquivalenceCounitComponents.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCommaMapEquivalenceCounitComponents.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCommaMapEquivalenceCounitComponents "article.tex" using GapCommaMapEquivalenceCounitComponents.Proofs
