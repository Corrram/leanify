import GapIntervalRecursion.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapIntervalRecursion.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapIntervalRecursion "article.tex" using GapIntervalRecursion.Proofs
