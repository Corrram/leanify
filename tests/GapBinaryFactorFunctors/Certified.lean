import GapBinaryFactorFunctors.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBinaryFactorFunctors.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBinaryFactorFunctors "article.tex" using GapBinaryFactorFunctors.Proofs
