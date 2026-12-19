import GapPreservedComplexFunctors.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPreservedComplexFunctors.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPreservedComplexFunctors "article.tex" using GapPreservedComplexFunctors.Proofs
