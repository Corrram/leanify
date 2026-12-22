import GapCoGrothendieckCompositionPseudofunctorValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoGrothendieckCompositionPseudofunctorValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoGrothendieckCompositionPseudofunctorValues "article.tex" using GapCoGrothendieckCompositionPseudofunctorValues.Proofs
