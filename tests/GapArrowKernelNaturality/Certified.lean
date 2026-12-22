import GapArrowKernelNaturality.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapArrowKernelNaturality.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapArrowKernelNaturality "article.tex" using GapArrowKernelNaturality.Proofs
