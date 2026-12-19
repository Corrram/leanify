import GapTeichmullerApproximation.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapTeichmullerApproximation.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapTeichmullerApproximation "article.tex" using GapTeichmullerApproximation.Proofs
