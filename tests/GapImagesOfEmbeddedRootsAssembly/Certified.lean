import GapImagesOfEmbeddedRootsAssembly.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfEmbeddedRootsAssembly.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfEmbeddedRootsAssembly "article.tex" using GapImagesOfEmbeddedRootsAssembly.Proofs
