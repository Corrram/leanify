import GapCosliceTriangleAssemblyValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCosliceTriangleAssemblyValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCosliceTriangleAssemblyValues "article.tex" using GapCosliceTriangleAssemblyValues.Proofs
