import GapImagesOfPolynomialConstants.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfPolynomialConstants.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfPolynomialConstants "article.tex" using GapImagesOfPolynomialConstants.Proofs
