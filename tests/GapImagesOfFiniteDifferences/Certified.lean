import GapImagesOfFiniteDifferences.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfFiniteDifferences.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfFiniteDifferences "article.tex" using GapImagesOfFiniteDifferences.Proofs
