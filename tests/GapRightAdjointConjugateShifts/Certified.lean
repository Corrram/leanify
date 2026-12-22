import GapRightAdjointConjugateShifts.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRightAdjointConjugateShifts.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRightAdjointConjugateShifts "article.tex" using GapRightAdjointConjugateShifts.Proofs
