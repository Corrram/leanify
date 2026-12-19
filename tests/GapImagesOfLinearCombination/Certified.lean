import GapImagesOfLinearCombination.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfLinearCombination.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfLinearCombination "article.tex" using GapImagesOfLinearCombination.Proofs
