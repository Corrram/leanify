import GapTopologicalKernelMaps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapTopologicalKernelMaps.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapTopologicalKernelMaps "article.tex" using GapTopologicalKernelMaps.Proofs
