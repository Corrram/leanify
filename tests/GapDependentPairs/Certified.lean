import GapDependentPairs.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDependentPairs.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDependentPairs "article.tex" using GapDependentPairs.Proofs
