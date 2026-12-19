import GapAdditiveGroupEquivalences.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAdditiveGroupEquivalences.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAdditiveGroupEquivalences "article.tex" using GapAdditiveGroupEquivalences.Proofs
