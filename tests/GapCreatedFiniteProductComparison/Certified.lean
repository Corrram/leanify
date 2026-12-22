import GapCreatedFiniteProductComparison.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCreatedFiniteProductComparison.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCreatedFiniteProductComparison "article.tex" using GapCreatedFiniteProductComparison.Proofs
