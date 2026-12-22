import GapScalarBasis.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapScalarBasis.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapScalarBasis "article.tex" using GapScalarBasis.Proofs
