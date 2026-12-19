import GapImagesOfIwasawaAssembly.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfIwasawaAssembly.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfIwasawaAssembly "article.tex" using GapImagesOfIwasawaAssembly.Proofs
