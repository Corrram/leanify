import GapCoalgebraCompositeTransportComponents.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoalgebraCompositeTransportComponents.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoalgebraCompositeTransportComponents "article.tex" using GapCoalgebraCompositeTransportComponents.Proofs
