import GapOrderedZeroExtensions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapOrderedZeroExtensions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapOrderedZeroExtensions "article.tex" using GapOrderedZeroExtensions.Proofs
