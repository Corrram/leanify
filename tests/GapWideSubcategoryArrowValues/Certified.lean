import GapWideSubcategoryArrowValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapWideSubcategoryArrowValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapWideSubcategoryArrowValues "article.tex" using GapWideSubcategoryArrowValues.Proofs
