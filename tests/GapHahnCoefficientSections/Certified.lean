import GapHahnCoefficientSections.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapHahnCoefficientSections.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapHahnCoefficientSections "article.tex" using GapHahnCoefficientSections.Proofs
