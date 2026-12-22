import GapKernelPairCoequalizers.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapKernelPairCoequalizers.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapKernelPairCoequalizers "article.tex" using GapKernelPairCoequalizers.Proofs
