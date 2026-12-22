import GapLeftLocalizedPointwiseValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLeftLocalizedPointwiseValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLeftLocalizedPointwiseValues "article.tex" using GapLeftLocalizedPointwiseValues.Proofs
