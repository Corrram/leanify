import GapConstantFamilyProducts.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapConstantFamilyProducts.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapConstantFamilyProducts "article.tex" using GapConstantFamilyProducts.Proofs
