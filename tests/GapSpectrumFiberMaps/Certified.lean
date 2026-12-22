import GapSpectrumFiberMaps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSpectrumFiberMaps.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSpectrumFiberMaps "article.tex" using GapSpectrumFiberMaps.Proofs
