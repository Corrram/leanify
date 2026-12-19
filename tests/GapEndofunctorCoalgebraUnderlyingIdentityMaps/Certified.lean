import GapEndofunctorCoalgebraUnderlyingIdentityMaps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapEndofunctorCoalgebraUnderlyingIdentityMaps.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapEndofunctorCoalgebraUnderlyingIdentityMaps "article.tex" using GapEndofunctorCoalgebraUnderlyingIdentityMaps.Proofs
