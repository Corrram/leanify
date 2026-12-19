import GapWeakKernelTriangles.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapWeakKernelTriangles.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapWeakKernelTriangles "article.tex" using GapWeakKernelTriangles.Proofs
