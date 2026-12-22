import GapIdentityComplexComponents.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapIdentityComplexComponents.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapIdentityComplexComponents "article.tex" using GapIdentityComplexComponents.Proofs
