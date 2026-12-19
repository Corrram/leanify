import GapMappedMultiforkComparisons.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMappedMultiforkComparisons.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMappedMultiforkComparisons "article.tex" using GapMappedMultiforkComparisons.Proofs
