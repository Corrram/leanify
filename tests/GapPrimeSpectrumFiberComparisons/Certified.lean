import GapPrimeSpectrumFiberComparisons.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPrimeSpectrumFiberComparisons.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPrimeSpectrumFiberComparisons "article.tex" using GapPrimeSpectrumFiberComparisons.Proofs
