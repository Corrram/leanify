import GapSingletonRefinementValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSingletonRefinementValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSingletonRefinementValues "article.tex" using GapSingletonRefinementValues.Proofs
