import GapImagesOfTwoSidedMultiplication.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfTwoSidedMultiplication.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfTwoSidedMultiplication "article.tex" using GapImagesOfTwoSidedMultiplication.Proofs
