import GapImagesOfGeneratorComparison.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfGeneratorComparison.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfGeneratorComparison "article.tex" using GapImagesOfGeneratorComparison.Proofs
