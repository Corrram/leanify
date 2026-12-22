import GapShortComplexReversals.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapShortComplexReversals.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapShortComplexReversals "article.tex" using GapShortComplexReversals.Proofs
