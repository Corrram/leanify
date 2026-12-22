import GapInjectiveKernelFactorizations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapInjectiveKernelFactorizations.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapInjectiveKernelFactorizations "article.tex" using GapInjectiveKernelFactorizations.Proofs
