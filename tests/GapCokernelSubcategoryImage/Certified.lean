import GapCokernelSubcategoryImage.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCokernelSubcategoryImage.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCokernelSubcategoryImage "article.tex" using GapCokernelSubcategoryImage.Proofs
