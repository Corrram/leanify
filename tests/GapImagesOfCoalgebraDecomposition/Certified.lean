import GapImagesOfCoalgebraDecomposition.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfCoalgebraDecomposition.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfCoalgebraDecomposition "article.tex" using GapImagesOfCoalgebraDecomposition.Proofs
