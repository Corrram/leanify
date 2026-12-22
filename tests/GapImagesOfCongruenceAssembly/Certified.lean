import GapImagesOfCongruenceAssembly.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfCongruenceAssembly.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfCongruenceAssembly "article.tex" using GapImagesOfCongruenceAssembly.Proofs
