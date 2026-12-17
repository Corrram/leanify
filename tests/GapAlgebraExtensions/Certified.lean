import GapAlgebraExtensions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAlgebraExtensions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAlgebraExtensions "article.tex" using GapAlgebraExtensions.Proofs
