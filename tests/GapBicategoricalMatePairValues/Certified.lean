import GapBicategoricalMatePairValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBicategoricalMatePairValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBicategoricalMatePairValues "article.tex" using GapBicategoricalMatePairValues.Proofs
