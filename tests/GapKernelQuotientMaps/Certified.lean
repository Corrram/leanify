import GapKernelQuotientMaps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapKernelQuotientMaps.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapKernelQuotientMaps "article.tex" using GapKernelQuotientMaps.Proofs
