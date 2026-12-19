import GapInducedHomIdentificationValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapInducedHomIdentificationValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapInducedHomIdentificationValues "article.tex" using GapInducedHomIdentificationValues.Proofs
