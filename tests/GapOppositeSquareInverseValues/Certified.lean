import GapOppositeSquareInverseValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapOppositeSquareInverseValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapOppositeSquareInverseValues "article.tex" using GapOppositeSquareInverseValues.Proofs
