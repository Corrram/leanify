import GapLocallyDiscreteOplaxObjectValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLocallyDiscreteOplaxObjectValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLocallyDiscreteOplaxObjectValues "article.tex" using GapLocallyDiscreteOplaxObjectValues.Proofs
