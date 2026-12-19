import GapSpectrumLocalizationNaturality.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSpectrumLocalizationNaturality.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSpectrumLocalizationNaturality "article.tex" using GapSpectrumLocalizationNaturality.Proofs
