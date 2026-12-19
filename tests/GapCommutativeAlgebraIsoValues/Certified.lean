import GapCommutativeAlgebraIsoValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCommutativeAlgebraIsoValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCommutativeAlgebraIsoValues "article.tex" using GapCommutativeAlgebraIsoValues.Proofs
