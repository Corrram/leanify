import GapAdjunctionMateFormula.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAdjunctionMateFormula.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAdjunctionMateFormula "article.tex" using GapAdjunctionMateFormula.Proofs
