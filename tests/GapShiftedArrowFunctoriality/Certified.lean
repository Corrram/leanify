import GapShiftedArrowFunctoriality.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapShiftedArrowFunctoriality.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapShiftedArrowFunctoriality "article.tex" using GapShiftedArrowFunctoriality.Proofs
