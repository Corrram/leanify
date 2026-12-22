import GapAlgEquivCompositionAssembly.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAlgEquivCompositionAssembly.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAlgEquivCompositionAssembly "article.tex" using GapAlgEquivCompositionAssembly.Proofs
