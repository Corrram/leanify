import GapSpectralPageDifferentialValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSpectralPageDifferentialValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSpectralPageDifferentialValues "article.tex" using GapSpectralPageDifferentialValues.Proofs
