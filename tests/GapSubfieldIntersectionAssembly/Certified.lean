import GapSubfieldIntersectionAssembly.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSubfieldIntersectionAssembly.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSubfieldIntersectionAssembly "article.tex" using GapSubfieldIntersectionAssembly.Proofs
