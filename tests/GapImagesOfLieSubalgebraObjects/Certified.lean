import GapImagesOfLieSubalgebraObjects.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfLieSubalgebraObjects.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfLieSubalgebraObjects "article.tex" using GapImagesOfLieSubalgebraObjects.Proofs
