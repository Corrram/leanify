import GapArtinianSpectrumPoints.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapArtinianSpectrumPoints.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapArtinianSpectrumPoints "article.tex" using GapArtinianSpectrumPoints.Proofs
