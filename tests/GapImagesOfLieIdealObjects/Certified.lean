import GapImagesOfLieIdealObjects.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfLieIdealObjects.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfLieIdealObjects "article.tex" using GapImagesOfLieIdealObjects.Proofs
