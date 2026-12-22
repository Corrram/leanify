import GapImagesOfQuotientFamilyAssembly.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfQuotientFamilyAssembly.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfQuotientFamilyAssembly "article.tex" using GapImagesOfQuotientFamilyAssembly.Proofs
