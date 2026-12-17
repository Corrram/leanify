import GapComputabilityData.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapComputabilityData.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapComputabilityData "article.tex" using GapComputabilityData.Proofs
