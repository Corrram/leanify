import GapAlgebraCompositeTransportComponents.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAlgebraCompositeTransportComponents.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAlgebraCompositeTransportComponents "article.tex" using GapAlgebraCompositeTransportComponents.Proofs
