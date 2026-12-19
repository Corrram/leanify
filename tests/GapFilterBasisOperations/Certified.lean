import GapFilterBasisOperations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFilterBasisOperations.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFilterBasisOperations "article.tex" using GapFilterBasisOperations.Proofs
