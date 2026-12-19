import GapImagesOfCoalgebraAssembly.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfCoalgebraAssembly.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfCoalgebraAssembly "article.tex" using GapImagesOfCoalgebraAssembly.Proofs
