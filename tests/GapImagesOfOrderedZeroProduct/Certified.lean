import GapImagesOfOrderedZeroProduct.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfOrderedZeroProduct.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfOrderedZeroProduct "article.tex" using GapImagesOfOrderedZeroProduct.Proofs
