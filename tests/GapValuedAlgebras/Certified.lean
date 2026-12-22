import GapValuedAlgebras.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapValuedAlgebras.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapValuedAlgebras "article.tex" using GapValuedAlgebras.Proofs
