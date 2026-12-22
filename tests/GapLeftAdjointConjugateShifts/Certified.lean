import GapLeftAdjointConjugateShifts.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLeftAdjointConjugateShifts.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLeftAdjointConjugateShifts "article.tex" using GapLeftAdjointConjugateShifts.Proofs
