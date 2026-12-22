import GapFilteredIntermediateValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFilteredIntermediateValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFilteredIntermediateValues "article.tex" using GapFilteredIntermediateValues.Proofs
