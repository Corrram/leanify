import GapMarkedLieRootKernels.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMarkedLieRootKernels.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMarkedLieRootKernels "article.tex" using GapMarkedLieRootKernels.Proofs
