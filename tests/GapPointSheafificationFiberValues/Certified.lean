import GapPointSheafificationFiberValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPointSheafificationFiberValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPointSheafificationFiberValues "article.tex" using GapPointSheafificationFiberValues.Proofs
