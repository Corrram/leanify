import GapCotridentMapComparisons.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCotridentMapComparisons.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCotridentMapComparisons "article.tex" using GapCotridentMapComparisons.Proofs
