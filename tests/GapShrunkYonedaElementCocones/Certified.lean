import GapShrunkYonedaElementCocones.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapShrunkYonedaElementCocones.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapShrunkYonedaElementCocones "article.tex" using GapShrunkYonedaElementCocones.Proofs
