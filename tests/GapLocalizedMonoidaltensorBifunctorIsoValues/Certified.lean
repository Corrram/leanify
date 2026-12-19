import GapLocalizedMonoidaltensorBifunctorIsoValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLocalizedMonoidaltensorBifunctorIsoValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLocalizedMonoidaltensorBifunctorIsoValues "article.tex" using GapLocalizedMonoidaltensorBifunctorIsoValues.Proofs
