import GapTruncationKernelFactorizations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapTruncationKernelFactorizations.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapTruncationKernelFactorizations "article.tex" using GapTruncationKernelFactorizations.Proofs
