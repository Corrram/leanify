import GapAlgebraHomAssemblyValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAlgebraHomAssemblyValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAlgebraHomAssemblyValues "article.tex" using GapAlgebraHomAssemblyValues.Proofs
