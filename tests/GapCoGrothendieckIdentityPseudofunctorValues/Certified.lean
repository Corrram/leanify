import GapCoGrothendieckIdentityPseudofunctorValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoGrothendieckIdentityPseudofunctorValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoGrothendieckIdentityPseudofunctorValues "article.tex" using GapCoGrothendieckIdentityPseudofunctorValues.Proofs
