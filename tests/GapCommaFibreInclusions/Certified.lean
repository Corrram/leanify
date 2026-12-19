import GapCommaFibreInclusions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCommaFibreInclusions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCommaFibreInclusions "article.tex" using GapCommaFibreInclusions.Proofs
