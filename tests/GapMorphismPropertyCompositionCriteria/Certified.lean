import GapMorphismPropertyCompositionCriteria.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMorphismPropertyCompositionCriteria.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMorphismPropertyCompositionCriteria "article.tex" using GapMorphismPropertyCompositionCriteria.Proofs
