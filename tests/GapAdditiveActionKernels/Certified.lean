import GapAdditiveActionKernels.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAdditiveActionKernels.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAdditiveActionKernels "article.tex" using GapAdditiveActionKernels.Proofs
