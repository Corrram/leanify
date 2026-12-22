import GapGradedTensorUnitComponents.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapGradedTensorUnitComponents.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapGradedTensorUnitComponents "article.tex" using GapGradedTensorUnitComponents.Proofs
