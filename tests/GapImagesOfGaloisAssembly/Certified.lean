import GapImagesOfGaloisAssembly.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfGaloisAssembly.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfGaloisAssembly "article.tex" using GapImagesOfGaloisAssembly.Proofs
