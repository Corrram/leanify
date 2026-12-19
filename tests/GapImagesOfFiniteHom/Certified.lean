import GapImagesOfFiniteHom.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfFiniteHom.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfFiniteHom "article.tex" using GapImagesOfFiniteHom.Proofs
