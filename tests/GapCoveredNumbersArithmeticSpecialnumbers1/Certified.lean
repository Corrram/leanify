import GapCoveredNumbersArithmeticSpecialnumbers1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoveredNumbersArithmeticSpecialnumbers1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoveredNumbersArithmeticSpecialnumbers1 "article.tex" using GapCoveredNumbersArithmeticSpecialnumbers1.Proofs
