import GapLocalizedKernels.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLocalizedKernels.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLocalizedKernels "article.tex" using GapLocalizedKernels.Proofs
