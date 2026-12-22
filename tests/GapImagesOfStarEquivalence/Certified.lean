import GapImagesOfStarEquivalence.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfStarEquivalence.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfStarEquivalence "article.tex" using GapImagesOfStarEquivalence.Proofs
