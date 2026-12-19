import GapInversePairAssemblyValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapInversePairAssemblyValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapInversePairAssemblyValues "article.tex" using GapInversePairAssemblyValues.Proofs
