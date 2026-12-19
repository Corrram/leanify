import GapMatrixLiftValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMatrixLiftValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMatrixLiftValues "article.tex" using GapMatrixLiftValues.Proofs
