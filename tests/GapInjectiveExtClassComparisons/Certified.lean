import GapInjectiveExtClassComparisons.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapInjectiveExtClassComparisons.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapInjectiveExtClassComparisons "article.tex" using GapInjectiveExtClassComparisons.Proofs
