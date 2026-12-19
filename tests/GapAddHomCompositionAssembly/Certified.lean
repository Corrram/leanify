import GapAddHomCompositionAssembly.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAddHomCompositionAssembly.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAddHomCompositionAssembly "article.tex" using GapAddHomCompositionAssembly.Proofs
