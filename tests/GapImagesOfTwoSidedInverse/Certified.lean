import GapImagesOfTwoSidedInverse.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfTwoSidedInverse.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfTwoSidedInverse "article.tex" using GapImagesOfTwoSidedInverse.Proofs
